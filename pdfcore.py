"""
pdfcore.py - engine for the Tenth-Line PDF tool (no GUI code in here).

Coordinate conventions
----------------------
* Every line is stored in "base page space": points (1/72"), origin at the
  top-left corner of the page as it looks when the source PDF is opened
  (i.e. after the PDF's own /Rotate, inside its crop box), y pointing DOWN.
* The user's per-page rotation (0/90/180/270, clockwise) is kept separately.
  Because lines live in base space they turn with the page if you rotate it
  later, and always stay put relative to the text.
"""
from __future__ import annotations

import copy
import hashlib
import io
import json
import math
import os
import sys
import zipfile
from dataclasses import asdict, dataclass, field

import pypdfium2 as pdfium
from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import stringWidth
from reportlab.pdfgen import canvas as rl_canvas

FORMAT_VERSION = 1
LABEL_FONT = "Helvetica"


class PasswordNeeded(Exception):
    pass


# --------------------------------------------------------------------------
# Remembered settings (a small JSON file in the user's config folder)
# --------------------------------------------------------------------------
FACTORY_DEFAULTS = {"width": 2.0, "color": "#000000", "label": "10", "size": 16.0,
                    "dotted": True, "smooth": False, "side": "right"}
FACTORY_PN = {"size": 48.0, "format": "{n}", "color": "#000000"}
SETTINGS_VERSION = 2


def settings_path():
    p = os.environ.get("TENTHLINE_SETTINGS")
    if p:
        return p
    if sys.platform.startswith("win"):
        base = os.environ.get("APPDATA") or os.path.expanduser("~")
    elif sys.platform == "darwin":
        base = os.path.expanduser("~/Library/Application Support")
    else:
        base = os.environ.get("XDG_CONFIG_HOME") or os.path.expanduser("~/.config")
    return os.path.join(base, "TenthLinePDF", "settings.json")


def _clean(src, factory):
    """Merge saved values over the factory ones, ignoring anything malformed."""
    out = dict(factory)
    if not isinstance(src, dict):
        return out
    for k, v in src.items():
        if k in factory and type(v) is type(factory[k]):
            out[k] = v
        elif k in factory and isinstance(factory[k], float) and isinstance(v, int) \
                and not isinstance(v, bool):
            out[k] = float(v)
    return out


def load_settings():
    try:
        with open(settings_path(), "r", encoding="utf-8") as f:
            raw = json.load(f)
    except (OSError, ValueError):
        raw = {}
    if not isinstance(raw, dict):
        raw = {}
    if raw.get("version", 1) < SETTINGS_VERSION:
        raw.pop("pn", None)      # older files stored the old factory page-number size, not a choice
    return {"defaults": _clean(raw.get("defaults"), FACTORY_DEFAULTS),
            "pn": _clean(raw.get("pn"), FACTORY_PN)}


def save_settings(settings):
    """Best effort: never let a read-only folder break the app."""
    try:
        path = settings_path()
        os.makedirs(os.path.dirname(path), exist_ok=True)
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(dict(settings, version=SETTINGS_VERSION), f, indent=1)
        os.replace(tmp, path)
        return True
    except OSError:
        return False


# --------------------------------------------------------------------------
# Geometry
# --------------------------------------------------------------------------
def display_size(w, h, rot):
    return (h, w) if rot in (90, 270) else (w, h)


def base_to_display(x, y, w, h, rot):
    """Base-space point -> point on the page as displayed after `rot` (cw)."""
    rot %= 360
    if rot == 0:
        return x, y
    if rot == 90:
        return h - y, x
    if rot == 180:
        return w - x, h - y
    return y, w - x  # 270


def display_to_base(u, v, w, h, rot):
    rot %= 360
    if rot == 0:
        return u, v
    if rot == 90:
        return v, h - u
    if rot == 180:
        return w - u, h - v
    return w - v, u  # 270


def dash_pattern(width):
    """(dash, gap) in points for a dotted line of the given thickness."""
    w = max(width, 0.8)
    return w * 1.5, w * 2.5


def smooth_points(pts, n=10):
    """Catmull-Rom spline through the control points, sampled as a polyline."""
    if len(pts) < 3:
        return [tuple(p) for p in pts]
    out = [tuple(pts[0])]
    for i in range(len(pts) - 1):
        p0 = pts[i - 1] if i > 0 else pts[i]
        p1, p2 = pts[i], pts[i + 1]
        p3 = pts[i + 2] if i + 2 < len(pts) else pts[i + 1]
        for k in range(1, n + 1):
            t = k / n
            t2, t3 = t * t, t * t * t
            out.append(tuple(
                0.5 * (2 * p1[j] + (-p0[j] + p2[j]) * t
                       + (2 * p0[j] - 5 * p1[j] + 4 * p2[j] - p3[j]) * t2
                       + (-p0[j] + 3 * p1[j] - 3 * p2[j] + p3[j]) * t3)
                for j in (0, 1)))
    return out


def dash_polylines(pts, on, off):
    """Chop a polyline into the dashes of a dotted line (list of polylines)."""
    out, cur = [], [tuple(pts[0])]
    drawing, remain = True, on
    for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
        seg = math.hypot(x1 - x0, y1 - y0)
        if seg == 0:
            continue
        pos = 0.0
        while seg - pos > remain:
            pos += remain
            t = pos / seg
            p = (x0 + (x1 - x0) * t, y0 + (y1 - y0) * t)
            if drawing:
                cur.append(p)
                out.append(cur)
                cur = []
            else:
                cur = [p]
            drawing = not drawing
            remain = on if drawing else off
        remain -= seg - pos
        if drawing:
            cur.append((x1, y1))
    if drawing and len(cur) > 1:
        out.append(cur)
    return out


def simplify(pts, tol):
    """Ramer-Douglas-Peucker: thin out a freehand stroke."""
    if len(pts) < 3:
        return list(pts)
    (ax, ay), (bx, by) = pts[0], pts[-1]
    dx, dy = bx - ax, by - ay
    L = math.hypot(dx, dy)
    best, bi = -1.0, 0
    for i in range(1, len(pts) - 1):
        px, py = pts[i]
        d = (math.hypot(px - ax, py - ay) if L == 0
             else abs(dy * (px - ax) - dx * (py - ay)) / L)
        if d > best:
            best, bi = d, i
    if best <= tol:
        return [pts[0], pts[-1]]
    return simplify(pts[:bi + 1], tol)[:-1] + simplify(pts[bi:], tol)


def column_point(line, col):
    """Base-space point where a line (extended along its end segment if it
    stops short) meets the label column `col` = {"axis": "x"|"y", "val": n}.
    None if the line runs parallel to the column."""
    ax = 0 if col["axis"] == "x" else 1
    ot, val = 1 - ax, col["val"]
    path = line.path()
    if len(path) < 2:
        return None
    for p, q in zip(path, path[1:]):                       # column crosses the line
        da, db = p[ax] - val, q[ax] - val
        if da == 0:
            return tuple(p)
        if da * db < 0:
            t = da / (da - db)
            pt = [0.0, 0.0]
            pt[ax], pt[ot] = val, p[ot] + (q[ot] - p[ot]) * t
            return tuple(pt)
    p, q = min(((path[0], path[1]), (path[-1], path[-2])), key=lambda e: abs(e[0][ax] - val))
    pt = [0.0, 0.0]
    if len(line.pts) > 2:                  # bent/curved: hold level from the end
        pt[ax], pt[ot] = val, p[ot]
        return tuple(pt)
    d = p[ax] - q[ax]                      # straight: carry on along its slope
    if abs(d) < 1e-9:
        return None
    t = (val - p[ax]) / d
    pt[ax], pt[ot] = val, p[ot] + (p[ot] - q[ot]) * t
    return tuple(pt)


def set_label_column(entry, w, h):
    """Put the label column just beyond the line ends on the page.

    Normally (lines run across the page) that is a vertical column just right
    of the right-most end. If the lines run up-and-down on screen it is a
    horizontal row just below the lowest end. Returns False if there are no
    lines.
    """
    if not entry.lines:
        return False
    rot = entry.rot
    across = 0.0
    ends = []
    for ln in entry.lines:
        a = base_to_display(*ln.pts[0], w, h, rot)
        b = base_to_display(*ln.pts[-1], w, h, rot)
        across += abs(b[0] - a[0]) - abs(b[1] - a[1])
        ends += [a, b]
    if across >= 0:                                        # vertical column
        u = max(p[0] for p in ends) + 3
        bx, by = display_to_base(u, 0, w, h, rot)
        entry.label_col = ({"axis": "x", "val": bx, "gap": 3.0} if rot in (0, 180)
                           else {"axis": "y", "val": by, "gap": 3.0})
    else:                                                  # horizontal row
        v = max(p[1] for p in ends) + 10
        bx, by = display_to_base(0, v, w, h, rot)
        entry.label_col = ({"axis": "y", "val": by, "gap": 10.0} if rot in (0, 180)
                           else {"axis": "x", "val": bx, "gap": 10.0})
    return True


def column_display(col, w, h, rot):
    """Where the label column sits on the DISPLAYED page, in points:
    ('v', x) for a vertical column or ('h', y) for a horizontal row."""
    if col["axis"] == "x":
        u, v = base_to_display(col["val"], 0, w, h, rot)
        return ("v", u) if rot in (0, 180) else ("h", v)
    u, v = base_to_display(0, col["val"], w, h, rot)
    return ("h", v) if rot in (0, 180) else ("v", u)


def column_dist(col, w, h, rot):
    """(kind, distance) of the column from the displayed page's right edge
    (kind 'v') or, for a horizontal row, from its bottom edge (kind 'h')."""
    kind, pos = column_display(col, w, h, rot)
    dw, dh = display_size(w, h, rot)
    return kind, (dw - pos if kind == "v" else dh - pos)


def column_at(kind, dist, w, h, rot, gap=3.0):
    """Build a label column `dist` points in from the right (or bottom) edge
    of a page with base size w x h shown at rotation `rot`."""
    dw, dh = display_size(w, h, rot)
    if kind == "v":
        bx, by = display_to_base(dw - dist, 0, w, h, rot)
        return ({"axis": "x", "val": bx, "gap": gap} if rot in (0, 180)
                else {"axis": "y", "val": by, "gap": gap})
    bx, by = display_to_base(0, dh - dist, w, h, rot)
    return ({"axis": "y", "val": by, "gap": gap} if rot in (0, 180)
            else {"axis": "x", "val": bx, "gap": gap})


def fit_lines_to_column(entry, col, only=None):
    """Extend or trim each line so it ends `gap` points short of the label
    column (the end nearer the column is the one that moves).

    A straight line keeps its slope. A bent or curved line has its last
    corner moved level to the column. Safe to call repeatedly while the
    column is dragged. Returns the number of lines changed.
    """
    ax = 0 if col["axis"] == "x" else 1
    ot = 1 - ax
    val, gap = col["val"], col.get("gap", 3.0)
    changed = 0
    for ln in (only if only is not None else entry.lines):
        pts = ln.pts
        mean = sum(p[ax] for p in pts) / len(pts)
        target = val - (1 if mean < val else -1) * gap
        i = 0 if abs(pts[0][ax] - val) < abs(pts[-1][ax] - val) else len(pts) - 1
        p = pts[i]
        if len(pts) == 2:
            q = pts[1 - i]
            d = p[ax] - q[ax]
            if abs(d) < 1e-6:
                continue                                   # runs parallel to the column
            t = (target - q[ax]) / d
            if t <= 0.02:
                continue                                   # column is behind the line
            new = [0.0, 0.0]
            new[ax], new[ot] = target, q[ot] + (p[ot] - q[ot]) * t
        else:
            new = [0.0, 0.0]
            new[ax], new[ot] = target, p[ot]
        if abs(new[0] - p[0]) + abs(new[1] - p[1]) > 0.01:
            pts[i] = new
            changed += 1
    return changed


def label_layout(line, w, h, rot, col=None):
    """Where a line's label goes, in DISPLAY space.

    With a page label column, every label starts at that column, level with
    its own line. Otherwise see below.

    Returns (u, v_centre, align) or None. By default the label sits just to
    the right of the line's right-hand end; if that would run off the page it
    flips to the left (and vice-versa for side='left').
    """
    if not line.label:
        return None
    if col:
        pt = column_point(line, col)
        if pt:
            u, v = base_to_display(pt[0], pt[1], w, h, rot)
            return u, v, "left"
    a = base_to_display(*line.pts[0], w, h, rot)
    b = base_to_display(*line.pts[-1], w, h, rot)
    lo, hi = (a, b) if a[0] <= b[0] else (b, a)
    tw = stringWidth(line.label, LABEL_FONT, line.size)
    dw = display_size(w, h, rot)[0]
    right = (hi[0] + 3, hi[1], "left")
    left = (lo[0] - 3, lo[1], "right")
    r_ok = hi[0] + 3 + tw <= dw - 1
    l_ok = lo[0] - 3 - tw >= 1
    if line.side == "left":
        return left if (l_ok or not r_ok) else right
    return right if (r_ok or not l_ok) else left


# --------------------------------------------------------------------------
# Model
# --------------------------------------------------------------------------
@dataclass
class TenthLine:
    pts: list                      # [[x, y], ...] in base space, at least 2
    width: float = 2.0
    color: str = "#000000"
    label: str = "10"
    size: float = 16.0             # label font size (pt)
    dotted: bool = True
    smooth: bool = False           # curve through the points instead of corners
    side: str = "right"            # which end the label sits at

    def path(self):
        """The points actually drawn (spline-sampled if smooth)."""
        if self.smooth and len(self.pts) > 2:
            return smooth_points(self.pts)
        return [tuple(p) for p in self.pts]

    @property
    def length(self):
        p = self.path()
        return sum(math.hypot(b[0] - a[0], b[1] - a[1]) for a, b in zip(p, p[1:]))

    @classmethod
    def from_dict(cls, d):
        d = dict(d)
        if "pts" not in d:  # older projects stored a straight segment
            d["pts"] = [[d.pop("x1"), d.pop("y1")], [d.pop("x2"), d.pop("y2")]]
        d.pop("x1", None); d.pop("y1", None); d.pop("x2", None); d.pop("y2", None)
        return cls(**d)


@dataclass
class PageEntry:
    src: int
    idx: int
    rot: int = 0
    lines: list = field(default_factory=list)
    label_col: dict = None          # {"axis": "x"|"y", "val": base coord} or None
    pn: int = None                  # page number set on THIS page (later pages continue from it)
    pn_pos: object = None           # None = inherit, "default" = lower right, [fx, fy] = custom


def line_angle(line, w, h, rot):
    """Slope of the line as displayed, in degrees from level (-90..90).
    Positive means it runs downhill towards the right."""
    a = base_to_display(*line.pts[0], w, h, rot)
    b = base_to_display(*line.pts[-1], w, h, rot)
    du, dv = b[0] - a[0], b[1] - a[1]
    if du < 0 or (du == 0 and dv < 0):
        du, dv = -du, -dv
    return math.degrees(math.atan2(dv, du))


def rotate_line(line, delta, w, h, rot):
    """Rotate a line by `delta` degrees (clockwise on screen) about its centre."""
    disp = [base_to_display(x, y, w, h, rot) for x, y in line.pts]
    a, b = disp[0], disp[-1]
    cx, cy = (a[0] + b[0]) / 2, (a[1] + b[1]) / 2
    c, s = math.cos(math.radians(delta)), math.sin(math.radians(delta))
    for p, (u, v) in zip(line.pts, disp):
        du, dv = u - cx, v - cy
        p[0], p[1] = display_to_base(cx + du * c - dv * s, cy + du * s + dv * c, w, h, rot)


def line_centre_v(line, w, h, rot):
    """Vertical position (display space) used to order lines top to bottom."""
    vs = [base_to_display(x, y, w, h, rot)[1] for x, y in line.pts]
    return sum(vs) / len(vs)


def renumber(lines, w, h, rot, step=10, start_line=None, skip_custom=False):
    """Label lines top-to-bottom as step, 2*step, 3*step...

    With start_line given, only the lines below it are changed: they continue
    from start_line's number (or from `step` if its label isn't a number).
    With skip_custom, lines whose label is text such as "A" are left alone and
    don't use up a number. Returns the number of labels changed.
    """
    def custom(l):
        t = l.label.strip()
        return bool(t) and not t.isdigit()

    pool = [l for l in lines if not (skip_custom and custom(l))]
    order = sorted(pool, key=lambda l: line_centre_v(l, w, h, rot))
    if start_line is None:
        n0, first = 0, order
    else:
        if start_line not in order:
            return 0
        i = order.index(start_line)
        lab = start_line.label.strip()
        n0 = (int(lab) if lab.isdigit() else step) // step if step else 0
        first = order[i + 1:]
    changed = 0
    for k, ln in enumerate(first, start=n0 + 1):
        new = str(step * k)
        if ln.label != new:
            ln.label, changed = new, changed + 1
    return changed


# --------------------------------------------------------------------------
# Page numbers
# --------------------------------------------------------------------------
PN_MARGIN = (36.0, 28.0)   # gap between a page number and the page edge
PN_PRESETS = ("br", "bc", "bl", "tr", "tc", "tl")   # bottom/top + right/centre/left


def page_numbers(pages):
    """-> [(number or None, position)] for every page, by position in the document.

    A number set on a page carries on, +1 per page, to the end of the document
    (or until a later page sets its own). The same goes for a position:
    None = default lower-right, a preset name such as "tc" (top centre), or
    [fx, fy] as fractions of the displayed page.
    """
    out, num, pos = [], None, None
    for e in pages:
        num = e.pn if e.pn is not None else (num + 1 if num is not None else None)
        if e.pn_pos == "default":
            pos = None
        elif isinstance(e.pn_pos, str):
            pos = e.pn_pos
        elif e.pn_pos is not None:
            pos = list(e.pn_pos)
        out.append((num, pos))
    return out


def pn_display_point(pos, dw, dh, size=12.0, tw=0.0):
    """Centre of the page number in display points. Corner and edge presets
    keep the whole number (width `tw`, height ~`size`) inside the margin."""
    if isinstance(pos, (list, tuple)):
        return pos[0] * dw, pos[1] * dh
    key = pos if pos in PN_PRESETS else "br"
    mx, my = PN_MARGIN
    u = {"r": dw - mx - tw / 2, "l": mx + tw / 2, "c": dw / 2}[key[1]]
    v = dh - my - size * 0.35 if key[0] == "b" else my + size * 0.35
    return max(0.0, u), max(0.0, v)


def format_pn(fmt, n):
    return fmt.replace("{n}", str(n)) if "{n}" in fmt else f"{fmt}{n}"


def apply_pn_position(pages, i, pos, follow, snap_pos, old_eff):
    """Set the number's position on page i.

    follow=True: it applies from page i to the end of the document.
    follow=False: page i only; the next page keeps where it was.
    Rebuilds from `snap_pos` (the pages' pn_pos before the change), so it can
    be called repeatedly while the number is being dragged.
    """
    for j, e in enumerate(pages):
        e.pn_pos = snap_pos[j]
    pages[i].pn_pos = pos
    if follow:
        for e in pages[i + 1:]:
            e.pn_pos = None
    elif i + 1 < len(pages) and snap_pos[i + 1] is None:
        pages[i + 1].pn_pos = (old_eff if isinstance(old_eff, str)
                               else list(old_eff) if old_eff else "default")


# --------------------------------------------------------------------------
# Images -> PDF pages
# --------------------------------------------------------------------------
IMAGE_EXTS = (".png", ".jpg", ".jpeg", ".tif", ".tiff", ".bmp", ".gif", ".webp")
A4 = (595.28, 841.89)
ASSUMED_DPI = 150.0


def image_to_pdf_bytes(path):
    """Turn an image file into a PDF (one page per frame of a multi-page TIFF).

    Page size comes from the image's own DPI (or 150 dpi if it has none). If
    that gives an odd size (a camera photo, a thumbnail) the image is scaled to
    fit an A4 page instead. JPEGs are embedded as they are, without
    recompression; everything else is embedded losslessly.
    """
    from PIL import Image
    from reportlab import rl_config

    with open(path, "rb") as f:
        raw = f.read()
    im = Image.open(io.BytesIO(raw))
    fmt = im.format
    old_a85 = rl_config.useA85
    rl_config.useA85 = 0            # raw binary image streams: ~25% smaller than ASCII85 text
    try:
        return _images_to_pdf(im, fmt, raw)
    finally:
        rl_config.useA85 = old_a85


def _images_to_pdf(im, fmt, raw):
    from PIL import Image, ImageOps
    from reportlab.lib.utils import ImageReader

    frames = getattr(im, "n_frames", 1) if fmt == "TIFF" else 1
    buf = io.BytesIO()
    c = rl_canvas.Canvas(buf)
    for k in range(frames):
        im.seek(k)
        info = dict(im.info)
        frame = im.copy()
        oriented = frame.getexif().get(0x0112, 1) in (None, 1)
        if not oriented:
            frame = ImageOps.exif_transpose(frame)
        # --- page size
        dpi = info.get("dpi")
        try:
            dx = float(dpi[0]) if dpi and float(dpi[0]) >= 50 else ASSUMED_DPI
            dy = float(dpi[1]) if dpi and float(dpi[1]) >= 50 else dx
        except (TypeError, ValueError, IndexError):
            dx = dy = ASSUMED_DPI
        wpt, hpt = frame.width * 72.0 / dx, frame.height * 72.0 / dy
        if not (200 <= max(wpt, hpt) <= 1000):
            box = (A4[1], A4[0]) if wpt > hpt else A4
            s = min(box[0] / wpt, box[1] / hpt)
            wpt, hpt = wpt * s, hpt * s
        # --- pixels
        if fmt == "JPEG" and oriented and frame.mode in ("RGB", "L"):
            source = ImageReader(io.BytesIO(raw))          # straight through, no recompression
        else:
            if frame.mode in ("RGBA", "LA", "PA") or (frame.mode == "P" and "transparency" in frame.info):
                rgba = frame.convert("RGBA")
                bg = Image.new("RGB", rgba.size, (255, 255, 255))
                bg.paste(rgba, mask=rgba.getchannel("A"))
                frame = bg
            elif frame.mode == "1":
                frame = frame.convert("L")
            elif frame.mode.startswith("I") or frame.mode == "F":
                try:
                    frame = frame.point(lambda v: v * (1 / 256.0)).convert("L")
                except Exception:
                    frame = frame.convert("L")
            elif frame.mode not in ("RGB", "L"):
                frame = frame.convert("RGB")
            source = ImageReader(frame)
        c.setPageSize((wpt, hpt))
        c.drawImage(source, 0, 0, wpt, hpt)
        c.showPage()
    c.save()
    return buf.getvalue()


class Source:
    """One imported PDF, kept in memory so projects are self-contained."""

    def __init__(self, name: str, data: bytes):
        self.name = name
        self.data = data
        self._pdf = None
        self._sizes = {}

    @property
    def pdf(self):
        if self._pdf is None:
            self._pdf = pdfium.PdfDocument(self.data)
        return self._pdf

    def size(self, idx):
        if idx not in self._sizes:
            page = self.pdf[idx]
            try:
                self._sizes[idx] = tuple(page.get_size())
            finally:
                page.close()
        return self._sizes[idx]

    def close(self):
        if self._pdf is not None:
            self._pdf.close()
            self._pdf = None


def _decrypt_if_needed(data: bytes, password):
    reader = PdfReader(io.BytesIO(data))
    if not reader.is_encrypted:
        return data
    if not reader.decrypt(password or ""):
        raise PasswordNeeded()
    writer = PdfWriter(clone_from=reader)
    out = io.BytesIO()
    writer.write(out)
    return out.getvalue()


class Project:
    def __init__(self):
        self.sources: list[Source] = []
        self.pages: list[PageEntry] = []
        self.pn_size = FACTORY_PN["size"]
        self.pn_format = FACTORY_PN["format"]
        self.pn_color = FACTORY_PN["color"]

    # ---- undo support --------------------------------------------------
    def snapshot(self):
        return copy.deepcopy(self.pages)

    def restore(self, snap):
        self.pages = copy.deepcopy(snap)

    # ---- importing -----------------------------------------------------
    def add_pdf(self, path, password=None, insert_at=None) -> int:
        """Import all pages of a PDF. Returns the number of pages added."""
        with open(path, "rb") as f:
            data = f.read()
        return self.add_pdf_bytes(data, os.path.basename(path), password, insert_at)

    def add_pdf_bytes(self, data, name, password=None, insert_at=None) -> int:
        data = _decrypt_if_needed(data, password)
        src = Source(name, data)
        n = len(src.pdf)  # raises if pdfium cannot open it
        self.sources.append(src)
        entries = [PageEntry(len(self.sources) - 1, i) for i in range(n)]
        if insert_at is None:
            insert_at = len(self.pages)
        self.pages[insert_at:insert_at] = entries
        return n

    def add_image(self, path, insert_at=None) -> int:
        """Import an image as page(s). Returns the number of pages added."""
        return self.add_pdf_bytes(image_to_pdf_bytes(path), os.path.basename(path),
                                  None, insert_at)

    def add_project(self, path, insert_at=None) -> int:
        """Merge another .tlp project into this one: its pages, lines, label
        columns, rotations and page-number settings come along.

        * Identical source PDFs are shared, not duplicated.
        * If page numbering is already running at the insertion point, the new
          pages simply continue it (and take on its position); otherwise they
          keep their own numbering.
        * If this project has no page numbers yet, it adopts the imported
          project's page-number size and format.
        Returns the number of pages added.
        """
        other = Project.load(path)
        if not other.pages:
            return 0
        if insert_at is None:
            insert_at = len(self.pages)
        active = insert_at > 0 and page_numbers(self.pages)[insert_at - 1][0] is not None
        had_numbers = any(e.pn is not None for e in self.pages)
        have = {hashlib.sha1(s.data).digest(): i for i, s in enumerate(self.sources)}
        remap = {}
        for i, s in enumerate(other.sources):
            h = hashlib.sha1(s.data).digest()
            if h not in have:
                self.sources.append(s)
                have[h] = len(self.sources) - 1
            remap[i] = have[h]
        for e in other.pages:
            e.src = remap[e.src]
            if active:
                e.pn = e.pn_pos = None
        self.pages[insert_at:insert_at] = other.pages
        if not had_numbers and not active and any(e.pn is not None for e in other.pages):
            self.pn_size, self.pn_format, self.pn_color = other.pn_size, other.pn_format, other.pn_color
        return len(other.pages)

    def propagate_label_column(self, i, fit=False):
        """Copy page i's label column to every following page, at the same
        distance from each page's right edge. With fit, each page's lines are
        also extended/trimmed to it. Returns the number of pages set."""
        src = self.pages[i].label_col
        if not src:
            return 0
        w, h = self.base_size(self.pages[i])
        kind, dist = column_dist(src, w, h, self.pages[i].rot)
        n = 0
        for e in self.pages[i + 1:]:
            ew, eh = self.base_size(e)
            e.label_col = column_at(kind, dist, ew, eh, e.rot, src.get("gap", 3.0))
            if fit and e.lines:
                fit_lines_to_column(e, e.label_col)
            n += 1
        return n

    # ---- page info / rendering ----------------------------------------
    def base_size(self, entry):
        return self.sources[entry.src].size(entry.idx)

    def render(self, entry, zoom):
        """Render a page (with user rotation applied) as a PIL image."""
        page = self.sources[entry.src].pdf[entry.idx]
        try:
            return page.render(scale=zoom, rotation=entry.rot).to_pil()
        finally:
            page.close()

    # ---- project file (.tlp = zip: project.json + sources/N.pdf) -------
    def save(self, path):
        used = sorted({e.src for e in self.pages})
        remap = {old: new for new, old in enumerate(used)}
        meta = {
            "version": FORMAT_VERSION,
            "pn": {"size": self.pn_size, "format": self.pn_format, "color": self.pn_color},
            "sources": [{"name": self.sources[o].name} for o in used],
            "pages": [
                {
                    "src": remap[e.src],
                    "idx": e.idx,
                    "rot": e.rot,
                    "lines": [asdict(l) for l in e.lines],
                    "label_col": e.label_col,
                    "pn": e.pn,
                    "pn_pos": e.pn_pos,
                }
                for e in self.pages
            ],
        }
        tmp = path + ".tmp"
        with zipfile.ZipFile(tmp, "w") as z:
            z.writestr("project.json", json.dumps(meta, indent=1), zipfile.ZIP_DEFLATED)
            for new, old in enumerate(used):
                z.writestr(f"sources/{new}.pdf", self.sources[old].data, zipfile.ZIP_STORED)
        os.replace(tmp, path)  # never leaves a half-written project behind

    @classmethod
    def load(cls, path):
        proj = cls()
        with zipfile.ZipFile(path) as z:
            meta = json.loads(z.read("project.json"))
            if meta.get("version", 0) > FORMAT_VERSION:
                raise ValueError("This project was made by a newer version of the tool.")
            for i, s in enumerate(meta["sources"]):
                proj.sources.append(Source(s["name"], z.read(f"sources/{i}.pdf")))
        pn = meta.get("pn") or {}
        proj.pn_size = float(pn.get("size", proj.pn_size))
        proj.pn_format = str(pn.get("format", proj.pn_format))
        proj.pn_color = str(pn.get("color", proj.pn_color))
        for p in meta["pages"]:
            proj.pages.append(
                PageEntry(p["src"], p["idx"], p.get("rot", 0) % 360,
                          [TenthLine.from_dict(l) for l in p.get("lines", [])],
                          p.get("label_col"), p.get("pn"), p.get("pn_pos"))
            )
        return proj

    # ---- export --------------------------------------------------------
    def export(self, path, progress=None):
        readers = {}
        writer = PdfWriter()
        total = len(self.pages)
        numbers = page_numbers(self.pages)
        for n, e in enumerate(self.pages):
            reader = readers.get(e.src)
            if reader is None:
                reader = readers[e.src] = PdfReader(io.BytesIO(self.sources[e.src].data))
            # Attach the page to the writer FIRST: newer pypdf (7.x) refuses to
            # modify pages that don't belong to a writer.
            page = writer.add_page(reader.pages[e.idx])
            num, pos = numbers[n]
            text = format_pn(self.pn_format, num) if num is not None else None
            if e.lines or text:
                # Bake the PDF's own /Rotate into the content so the page is
                # upright with /Rotate 0; then drawing is simple.
                page.transfer_rotation_to_content()
                box = page.cropbox
                L, B = float(box.left), float(box.bottom)
                W, H = float(box.width), float(box.height)
                pn = None
                if text:
                    tw = stringWidth(text, LABEL_FONT, self.pn_size)
                    u, v = pn_display_point(pos, *display_size(W, H, e.rot), self.pn_size, tw)
                    pn = (text, u, v)
                page.merge_page(self._overlay(e, L, B, W, H, pn, self.pn_size, self.pn_color))
            if e.rot:
                page.rotate(e.rot)
            if progress:
                progress(n + 1, total)
        tmp = path + ".tmp"
        with open(tmp, "wb") as f:
            writer.write(f)
        os.replace(tmp, path)

    @staticmethod
    def _overlay(e, L, B, W, H, pn=None, pn_size=12.0, pn_color="#000000"):
        """One-page PDF containing this page's lines, in upright content space."""
        buf = io.BytesIO()
        c = rl_canvas.Canvas(buf, pagesize=(L + W, B + H))

        def to_pdf(x, y):  # base space (top-left, y down) -> PDF user space
            return L + x, B + H - y

        for ln in e.lines:
            col = HexColor(ln.color)
            c.setStrokeColor(col)
            c.setLineWidth(ln.width)
            c.setLineCap(0)
            c.setLineJoin(1)
            if ln.dotted:
                on, off = dash_pattern(ln.width)
                c.setDash([on, off], 0)
            else:
                c.setDash([], 0)
            path = c.beginPath()
            for k, (px, py) in enumerate(ln.path()):
                X, Y = to_pdf(px, py)
                (path.moveTo if k == 0 else path.lineTo)(X, Y)
            c.drawPath(path, stroke=1, fill=0)
            c.setDash([], 0)

            lay = label_layout(ln, W, H, e.rot, e.label_col)
            if lay:
                u, v, align = lay
                bx, by = display_to_base(u, v + ln.size * 0.35, W, H, e.rot)
                px, py = to_pdf(bx, by)
                c.saveState()
                c.translate(px, py)
                c.rotate(e.rot)  # counter-act the clockwise page rotation
                c.setFillColor(col)
                c.setFont(LABEL_FONT, ln.size)
                (c.drawRightString if align == "right" else c.drawString)(0, 0, ln.label)
                c.restoreState()
        if pn:                                  # page number, centred on its spot
            text, u, v = pn
            bx, by = display_to_base(u, v + pn_size * 0.35, W, H, e.rot)
            px, py = to_pdf(bx, by)
            c.saveState()
            c.translate(px, py)
            c.rotate(e.rot)
            try:
                c.setFillColor(HexColor(pn_color))
            except Exception:                      # a damaged colour value must not stop export
                c.setFillColor(HexColor("#000000"))
            c.setFont(LABEL_FONT, pn_size)
            c.drawCentredString(0, 0, text)
            c.restoreState()
        c.showPage()
        c.save()
        buf.seek(0)
        return PdfReader(buf).pages[0]
