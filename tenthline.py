#!/usr/bin/env python3
"""
Tenth-Line PDF tool
-------------------
Import PDFs, images and other projects, rotate pages one by one, draw "tenth-line" markers of any length
on them, save the whole job as a project (.tlp) and keep working, then export
a finished PDF with the lines burned in.

Install:   pip install pypdf pypdfium2 reportlab pillow
Run:       python tenthline.py
"""
import copy
import math
import os
import re
import tkinter as tk
from tkinter import colorchooser, filedialog, messagebox, simpledialog, ttk

import webbrowser

from PIL import ImageTk

import pdfcore as core

APP = "Tenth-Line PDF Tool"
PAD = 12            # blank border around the page on screen (pixels)
GRAB = 9            # pixel radius for grabbing a line end
SHIFT, CTRL = 0x0001, 0x0004
SEL_COLOR = "#1e90ff"

version = "1.0.0"

class ScrollFrame(ttk.Frame):
    """A frame whose contents scroll up and down. The scrollbar only appears
    when the contents are taller than the space available. Put widgets in
    `.inner`."""

    def __init__(self, parent, width=290):
        super().__init__(parent)
        self.canvas = tk.Canvas(self, highlightthickness=0, borderwidth=0, width=width,
                                yscrollincrement=20)
        self.vbar = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
        self.canvas.configure(yscrollcommand=self.vbar.set)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.inner = ttk.Frame(self.canvas, padding=6)
        self._win = self.canvas.create_window(0, 0, window=self.inner, anchor="nw")
        self._bar_shown = False
        self.inner.bind("<Configure>", lambda e: self.relayout())
        self.canvas.bind("<Configure>", lambda e: self.relayout())

    def relayout(self):
        width = max(self.canvas.winfo_width(), 1)
        need = self.inner.winfo_reqheight()
        have = self.canvas.winfo_height()
        self.canvas.itemconfigure(self._win, width=width)
        self.canvas.configure(scrollregion=(0, 0, width, max(need, have)))
        want = need > have > 1
        if want and not self._bar_shown:
            self.vbar.pack(side="right", fill="y", before=self.canvas)
            self._bar_shown = True
        elif not want and self._bar_shown:
            self.vbar.pack_forget()
            self._bar_shown = False
            self.canvas.yview_moveto(0)

    def scroll(self, units):
        if self._bar_shown:
            self.canvas.yview_scroll(units, "units")


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.geometry("1280x860")
        self.settings = core.load_settings()          # remembered between sessions
        self.defaults = dict(self.settings["defaults"])
        self.proj = self.make_project()
        self.path = None
        self.dirty = False
        self.cur = -1
        self.zoom = 1.0
        self.sel = None            # selected TenthLine
        self.undo, self.redo = [], []
        self.drag = None
        self.photo = None
        self._updating = False
        self._lb_programmatic = False
        self.pending = None        # start point of a click-click line, canvas coords
        self.new_angle = 0.0       # slope used for new "drag" lines (degrees)
        self._build_menu()
        self._build_ui()
        self.sync_style_panel()
        self.refresh_pn_panel()
        self._bind_keys()
        self.update_title()
        self.protocol("WM_DELETE_WINDOW", self.on_close)

    # ------------------------------------------------------------------ UI
    def _build_menu(self):
        m = tk.Menu(self)
        self.config(menu=m)

        f = tk.Menu(m, tearoff=0)
        m.add_cascade(label="File", menu=f)
        f.add_command(label="New project", command=self.close_project)
        f.add_command(label="Open project…", accelerator="Ctrl+O", command=self.open_project)
        f.add_command(label="Save project", accelerator="Ctrl+S", command=self.save_project)
        f.add_command(label="Save project as…", command=self.save_project_as)
        f.add_command(label="Close PDF / project", accelerator="Ctrl+W", command=self.close_project)
        f.add_separator()
        f.add_command(label="Import PDF / image / project at end…", accelerator="Ctrl+I",
                      command=lambda: self.import_files("end"))
        f.add_command(label="Insert PDF / image / project after current page…",
                      command=lambda: self.import_files("after"))
        f.add_command(label="Export PDF…", accelerator="Ctrl+E", command=self.export_pdf)
        f.add_separator()
        f.add_command(label="Quit", command=self.on_close)

        e = tk.Menu(m, tearoff=0)
        m.add_cascade(label="Edit", menu=e)
        e.add_command(label="Undo", accelerator="Ctrl+Z", command=self.do_undo)
        e.add_command(label="Redo", accelerator="Ctrl+Y", command=self.do_redo)
        e.add_separator()
        e.add_command(label="Delete selected line", accelerator="Del", command=self.delete_line)
        e.add_command(label="Copy selected line to other pages…", command=self.copy_line_to_pages)
        e.add_separator()
        e.add_command(label="Reset line style to defaults (16 pt label, 2 pt line)",
                      command=self.reset_defaults)
        e.add_separator()
        e.add_command(label="Number lines on this page (10, 20, 30…)", command=self.number_page)
        e.add_command(label="Number lines below selected line", command=self.number_from_selected)
        e.add_command(label="Number lines on ALL pages", command=self.number_all_pages)
        e.add_separator()
        e.add_command(label="Align labels in one column (this page)", command=self.align_labels)
        e.add_command(label="Align labels in one column (ALL pages)",
                      command=lambda: self.align_labels(True))
        e.add_command(label="Release labels (back to line ends)", command=self.release_labels)

        p = tk.Menu(m, tearoff=0)
        m.add_cascade(label="Page", menu=p)
        p.add_command(label="Rotate clockwise", accelerator="Ctrl+R",
                      command=lambda: self.rotate_pages(90))
        p.add_command(label="Rotate counter-clockwise", accelerator="Ctrl+Shift+R",
                      command=lambda: self.rotate_pages(-90))
        p.add_command(label="Rotate 180°", command=lambda: self.rotate_pages(180))
        p.add_separator()
        p.add_command(label="Move up", command=lambda: self.move_pages(-1))
        p.add_command(label="Move down", command=lambda: self.move_pages(1))
        p.add_command(label="Delete page(s)", command=self.delete_pages)

        n = tk.Menu(m, tearoff=0)
        m.add_cascade(label="Page numbers", menu=n)
        n.add_command(label="Number pages from this page…", command=self.pn_set_here)
        n.add_command(label="Number whole document from 1", command=self.pn_whole)
        n.add_command(label="Move number back to lower-right (from this page)",
                      command=lambda: self.pn_apply_preset("Bottom right (default)"))
        n.add_command(label="Reset page-number size, format and colour",
                      command=self.pn_reset_settings)
        n.add_separator()
        n.add_command(label="Remove all page numbers", command=self.pn_clear)

        v = tk.Menu(m, tearoff=0)
        m.add_cascade(label="View", menu=v)
        v.add_command(label="Zoom in", accelerator="Ctrl++", command=lambda: self.set_zoom(self.zoom * 1.25))
        v.add_command(label="Zoom out", accelerator="Ctrl+-", command=lambda: self.set_zoom(self.zoom / 1.25))
        v.add_command(label="Fit width", command=self.fit_width)

        a = tk.Menu(m, tearoff=0)
        m.add_cascade(label="Help", menu=a)
        a.add_command(label="About", command=lambda: messagebox.showinfo(APP, f"A tool to assist with tenth-lining Records of Appeal among other documents. It can also add page numbers, rotate and re-order PDFs among other tasks\n\nMade by Kibanya G in November of 2026\n\nVersion: {version}\n\nThis program is free software, licensed under the MIT License."))
        a.add_command(label="Find the latest version here", command=lambda: webbrowser.open_new_tab("https://github.com/Kimedero/TenthLinePDFTool"))                      

    def _build_ui(self):
        # toolbar
        tb = ttk.Frame(self, padding=4)
        tb.pack(side="top", fill="x")
        for text, cmd in [("Import…", lambda: self.import_files("end")),
                          ("Save", self.save_project),
                          ("Export PDF", self.export_pdf)]:
            ttk.Button(tb, text=text, command=cmd).pack(side="left", padx=2)
        ttk.Separator(tb, orient="vertical").pack(side="left", fill="y", padx=8)
        ttk.Button(tb, text="⟲ Rotate", command=lambda: self.rotate_pages(-90)).pack(side="left", padx=2)
        ttk.Button(tb, text="Rotate ⟳", command=lambda: self.rotate_pages(90)).pack(side="left", padx=2)
        ttk.Separator(tb, orient="vertical").pack(side="left", fill="y", padx=8)
        ttk.Button(tb, text="−", width=3, command=lambda: self.set_zoom(self.zoom / 1.25)).pack(side="left")
        self.zoom_lbl = ttk.Label(tb, text="100%", width=6, anchor="center")
        self.zoom_lbl.pack(side="left")
        ttk.Button(tb, text="+", width=3, command=lambda: self.set_zoom(self.zoom * 1.25)).pack(side="left")
        ttk.Button(tb, text="Fit width", command=self.fit_width).pack(side="left", padx=6)

        # status bar
        self.status = tk.StringVar(value="Import a PDF to begin.")
        ttk.Label(self, textvariable=self.status, relief="sunken", anchor="w",
                  padding=(6, 2)).pack(side="bottom", fill="x")

        panes = ttk.PanedWindow(self, orient="horizontal")
        panes.pack(fill="both", expand=True)

        # left: page list
        left = ttk.Frame(panes, width=230)
        ttk.Label(left, text="Pages (Ctrl/Shift-click for several)").pack(anchor="w", padx=4)
        lf = ttk.Frame(left)
        lf.pack(fill="both", expand=True)
        self.lb = tk.Listbox(lf, selectmode="extended", exportselection=False, activestyle="none")
        sb = ttk.Scrollbar(lf, command=self.lb.yview)
        self.lb.config(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.lb.pack(side="left", fill="both", expand=True)
        self.lb.bind("<<ListboxSelect>>", self.on_page_list_select)
        bf = ttk.Frame(left)
        bf.pack(fill="x", pady=3)
        ttk.Button(bf, text="▲", width=3, command=lambda: self.move_pages(-1)).pack(side="left", padx=2)
        ttk.Button(bf, text="▼", width=3, command=lambda: self.move_pages(1)).pack(side="left", padx=2)
        ttk.Button(bf, text="Delete page", command=self.delete_pages).pack(side="left", padx=2)
        panes.add(left, weight=0)

        # centre: canvas
        mid = ttk.Frame(panes)
        self.canvas = tk.Canvas(mid, bg="#6b6f76", highlightthickness=0, cursor="crosshair")
        vs = ttk.Scrollbar(mid, orient="vertical", command=self.canvas.yview)
        hs = ttk.Scrollbar(mid, orient="horizontal", command=self.canvas.xview)
        self.canvas.config(yscrollcommand=vs.set, xscrollcommand=hs.set)
        vs.pack(side="right", fill="y")
        hs.pack(side="bottom", fill="x")
        self.canvas.pack(side="left", fill="both", expand=True)
        panes.add(mid, weight=1)

        # right: line properties
        nb = ttk.Notebook(panes)
        lines_sf = ScrollFrame(nb)
        nb.add(lines_sf, text="Lines")
        right = lines_sf.inner
        pn_sf = ScrollFrame(nb)
        nb.add(pn_sf, text="Page numbers")
        self._build_pn_tab(pn_sf.inner)
        ttk.Label(right, text="Tenth-line", font=("TkDefaultFont", 11, "bold")).pack(anchor="w")
        ttk.Label(right, text="Drag on the page to draw a line (Shift = any angle).\n"
                              "Click a line to select it, then:\n"
                              "  • drag it to move it\n"
                              "  • drag a square end to resize\n"
                              "  • drag a ○ to bend it (add a corner)\n"
                              "  • right-click a corner to remove it\n"
                              "  • drag the blue ● beyond its right end to\n"
                              "    tilt it (snaps level), or set its Angle,\n"
                              "    or press , and . (Shift = 1° steps)\n"
                              "  • Shift-drag an end to change its slope",
                  justify="left", foreground="#555").pack(anchor="w", pady=(2, 6))

        self.var_mode = tk.StringVar(value="drag")
        mf = ttk.LabelFrame(right, text="Drawing", padding=4)
        mf.pack(fill="x")
        for text, val in (("Drag along the line (uses Angle below)", "drag"),
                          ("Click start, then click end (any slope)", "click"),
                          ("Freehand", "free")):
            ttk.Radiobutton(mf, text=text, value=val, variable=self.var_mode,
                            command=self.cancel_pending).pack(anchor="w")

        self.var_width = tk.StringVar(value=f"{self.defaults['width']:g}")
        self.var_label = tk.StringVar(value=self.defaults['label'])
        self.var_size = tk.StringVar(value=f"{self.defaults['size']:g}")
        self.var_side = tk.StringVar(value=self.defaults['side'])
        self.var_length = tk.StringVar()
        self.var_dotted = tk.BooleanVar(value=self.defaults['dotted'])
        self.var_smooth = tk.BooleanVar(value=self.defaults['smooth'])
        self.var_step = tk.StringVar(value="10")
        self.var_auto = tk.BooleanVar(value=True)
        self.var_fit = tk.BooleanVar(value=True)
        self.var_col_follow = tk.BooleanVar(value=True)
        self.var_col_dist = tk.StringVar(value="")
        self.var_col_dist_lbl = tk.StringVar(value="From right edge (pt)")
        self.var_angle = tk.StringVar(value="0")

        grid = ttk.Frame(right)
        grid.pack(fill="x", pady=(6, 0))

        def row(r, text, widget):
            ttk.Label(grid, text=text).grid(row=r, column=0, sticky="w", pady=2)
            widget.grid(row=r, column=1, sticky="e")

        ent = ttk.Entry(grid, width=9, textvariable=self.var_label)
        ent.bind("<Return>", self.apply_style)
        ent.bind("<FocusOut>", self.apply_style)
        row(0, "Label", ent)
        sp = ttk.Spinbox(grid, from_=4, to=48, increment=1, width=7,
                         textvariable=self.var_size, command=self.apply_style)
        sp.bind("<Return>", self.apply_style)
        sp.bind("<FocusOut>", self.apply_style)
        row(1, "Label size (pt)", sp)
        cb = ttk.Combobox(grid, width=7, state="readonly", values=("right", "left"),
                          textvariable=self.var_side)
        cb.bind("<<ComboboxSelected>>", self.apply_style)
        row(2, "Label side", cb)
        sw = ttk.Spinbox(grid, from_=0.25, to=12, increment=0.25, width=7,
                         textvariable=self.var_width, command=self.apply_style)
        sw.bind("<Return>", self.apply_style)
        sw.bind("<FocusOut>", self.apply_style)
        row(3, "Thickness (pt)", sw)
        self.btn_color = tk.Button(grid, width=7, relief="groove", command=self.pick_color)
        row(4, "Colour", self.btn_color)
        self.ent_length = ttk.Entry(grid, width=9, textvariable=self.var_length)
        self.ent_length.bind("<Return>", self.apply_length)
        self.ent_length.bind("<FocusOut>", self.apply_length)
        row(5, "Length (pt)", self.ent_length)
        sa = ttk.Spinbox(grid, from_=-90, to=90, increment=0.1, width=7,
                         textvariable=self.var_angle, command=self.apply_angle)
        sa.bind("<Return>", self.apply_angle)
        sa.bind("<FocusOut>", self.apply_angle)
        row(6, "Angle (°, ↘ is +)", sa)
        grid.columnconfigure(0, weight=1)

        af = ttk.Frame(right)
        af.pack(fill="x", pady=(4, 0))
        ttk.Button(af, text="Level", width=6, command=self.level_line).pack(side="left", padx=2)
        ttk.Button(af, text="Use this angle for new lines",
                   command=self.use_angle_for_new).pack(side="left", padx=2)
        ttk.Button(right, text="Set ALL lines on this page to this angle",
                   command=self.angle_all).pack(fill="x", pady=(2, 0))

        ttk.Checkbutton(right, text="Dotted line (untick for solid)", variable=self.var_dotted,
                        command=self.apply_style).pack(anchor="w", pady=(4, 0))
        ttk.Checkbutton(right, text="Smooth curve through the corners", variable=self.var_smooth,
                        command=self.apply_style).pack(anchor="w")
        ttk.Label(right, text="New lines use the style you set last (remembered next time). "
                              "To go back to 16 pt / 2 pt: Edit → Reset line style to defaults.",
                  foreground="#555", wraplength=250, justify="left").pack(anchor="w")

        nf = ttk.LabelFrame(right, text="Numbering", padding=4)
        nf.pack(fill="x", pady=8)
        ttk.Checkbutton(nf, text="Auto-number as I draw, move or delete",
                        variable=self.var_auto, command=self.auto_number).pack(anchor="w")
        sr = ttk.Frame(nf)
        sr.pack(fill="x")
        ttk.Label(sr, text="Step").pack(side="left")
        ttk.Spinbox(sr, from_=1, to=100, width=5, textvariable=self.var_step).pack(side="left", padx=4)
        ttk.Button(nf, text="Re-number whole page (10, 20, 30…)",
                   command=self.number_page).pack(fill="x", pady=(4, 2))
        ttk.Button(nf, text="Number lines below selected line",
                   command=self.number_from_selected).pack(fill="x")

        lf2 = ttk.LabelFrame(right, text="Label alignment", padding=4)
        lf2.pack(fill="x", pady=(0, 6))
        ttk.Checkbutton(lf2, text="Also extend / trim lines to the column",
                        variable=self.var_fit, command=self.fit_toggled).pack(anchor="w")
        ttk.Checkbutton(lf2, text="Carry to the following pages\n(same distance from the right edge)",
                        variable=self.var_col_follow, command=self.col_follow_toggled
                        ).pack(anchor="w", pady=(2, 0))
        ttk.Button(lf2, text="Align labels in one column",
                   command=self.align_labels).pack(fill="x", pady=(2, 0))
        r2 = ttk.Frame(lf2)
        r2.pack(fill="x", pady=(2, 0))
        ttk.Button(r2, text="All pages (own edges)", command=lambda: self.align_labels(True)
                   ).pack(side="left", expand=True, fill="x")
        ttk.Button(r2, text="Release", command=self.release_labels
                   ).pack(side="left", expand=True, fill="x")
        df = ttk.Frame(lf2)
        df.pack(fill="x", pady=(4, 0))
        ttk.Label(df, textvariable=self.var_col_dist_lbl).pack(side="left")
        ed = ttk.Entry(df, width=8, textvariable=self.var_col_dist)
        ed.pack(side="right")
        ed.bind("<Return>", self.apply_col_dist)
        ed.bind("<FocusOut>", self.apply_col_dist)
        ttk.Label(lf2, text="Drag the pink guide to move the column\n"
                            "(lines follow it while the tick-box is on).",
                  foreground="#555", justify="left").pack(anchor="w")

        row2 = ttk.Frame(right)
        row2.pack(fill="x", pady=4)
        ttk.Button(row2, text="Delete line", command=self.delete_line).pack(side="left", padx=2)
        ttk.Button(row2, text="Copy to pages…", command=self.copy_line_to_pages).pack(side="left", padx=2)

        ttk.Label(right, text="Lines on this page").pack(anchor="w", pady=(6, 0))
        self.line_lb = tk.Listbox(right, height=8, exportselection=False, activestyle="none")
        self.line_lb.pack(fill="both", expand=True)
        self.line_lb.bind("<<ListboxSelect>>", self.on_line_list_select)
        panes.add(nb, weight=0)

        c = self.canvas
        c.bind("<ButtonPress-1>", self.on_press)
        c.bind("<B1-Motion>", self.on_motion)
        c.bind("<ButtonRelease-1>", self.on_release)
        c.bind("<Motion>", self.on_hover)
        for ev in ("<Button-3>", "<Button-2>", "<Control-Button-1>"):
            c.bind(ev, self.on_rclick)
        for ev in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            c.bind(ev, self.on_wheel)

    def _wheel_router(self, ev):
        """Mouse wheel scrolls the side-panel tab under the pointer (not the page view)."""
        try:
            w = self.winfo_containing(ev.x_root, ev.y_root)
        except (KeyError, tk.TclError):
            return
        if w is not None and w.winfo_class() == "Listbox":
            return                                   # let lists scroll themselves
        while w is not None:
            if isinstance(w, ScrollFrame):
                up = getattr(ev, "num", 0) == 4 or getattr(ev, "delta", 0) > 0
                w.scroll(-2 if up else 2)
                return
            w = getattr(w, "master", None)

    def _bind_keys(self):
        for seq in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            self.bind_all(seq, self._wheel_router, add="+")
        self.bind("<Control-w>", lambda e: self.close_project())
        self.bind("<Control-s>", lambda e: self.save_project())
        self.bind("<Control-o>", lambda e: self.open_project())
        self.bind("<Control-i>", lambda e: self.import_files("end"))
        self.bind("<Control-e>", lambda e: self.export_pdf())
        self.bind("<Control-z>", lambda e: self.do_undo())
        self.bind("<Control-y>", lambda e: self.do_redo())
        self.bind("<Control-Shift-Z>", lambda e: self.do_redo())
        self.bind("<Control-r>", lambda e: self.rotate_pages(90))
        self.bind("<Control-Shift-R>", lambda e: self.rotate_pages(-90))
        self.bind("<Control-plus>", lambda e: self.set_zoom(self.zoom * 1.25))
        self.bind("<Control-equal>", lambda e: self.set_zoom(self.zoom * 1.25))
        self.bind("<Control-minus>", lambda e: self.set_zoom(self.zoom / 1.25))
        c = self.canvas
        c.bind("<Escape>", lambda e: self.cancel_pending())
        for key, d in (("comma", -0.1), ("period", 0.1), ("less", -1.0), ("greater", 1.0)):
            c.bind(f"<{key}>", lambda e, d=d: self.tilt(d))
        c.bind("<Delete>", lambda e: self.delete_line())
        c.bind("<BackSpace>", lambda e: self.delete_line())
        c.bind("<Prior>", lambda e: self.goto(self.cur - 1))
        c.bind("<Next>", lambda e: self.goto(self.cur + 1))
        for key, (du, dv) in {"Left": (-1, 0), "Right": (1, 0), "Up": (0, -1), "Down": (0, 1)}.items():
            c.bind(f"<{key}>", lambda e, du=du, dv=dv: self.nudge(du, dv, big=bool(e.state & SHIFT)))
            c.bind(f"<Shift-{key}>", lambda e, du=du, dv=dv: self.nudge(du, dv, big=True))

    # ------------------------------------------------------- housekeeping
    def make_project(self):
        p = core.Project()
        p.pn_size = self.settings["pn"]["size"]
        p.pn_format = self.settings["pn"]["format"]
        p.pn_color = self.settings["pn"]["color"]
        return p

    def persist(self):
        self.settings["defaults"] = dict(self.defaults)
        core.save_settings(self.settings)

    def update_title(self):
        name = os.path.basename(self.path) if self.path else "Untitled"
        self.title(f"{name}{'*' if self.dirty else ''} — {APP}")

    def set_dirty(self, v=True):
        self.dirty = v
        self.update_title()

    def push_undo(self):
        self.undo.append(self.proj.snapshot())
        del self.undo[:-100]
        self.redo.clear()
        self.set_dirty()

    def do_undo(self):
        if self.undo:
            self.redo.append(self.proj.snapshot())
            self.proj.restore(self.undo.pop())
            self.after_restore()

    def do_redo(self):
        if self.redo:
            self.undo.append(self.proj.snapshot())
            self.proj.restore(self.redo.pop())
            self.after_restore()

    def after_restore(self):
        self.sel = None
        self.set_dirty()
        n = len(self.proj.pages)
        self.cur = min(self.cur, n - 1)
        self.refresh_page_list([self.cur] if self.cur >= 0 else [])
        self.show_page()

    def confirm_discard(self):
        if not self.dirty:
            return True
        r = messagebox.askyesnocancel(APP, "Save changes to the project first?")
        if r is None:
            return False
        if r:
            return self.save_project()
        return True

    def on_close(self):
        if self.confirm_discard():
            self.destroy()

    # ----------------------------------------------------------- file ops
    def close_project(self):
        """Close everything that is open (asking about unsaved changes first)
        so the next import starts a fresh document instead of adding to this one."""
        if not self.confirm_discard():
            return
        for s in self.proj.sources:
            s.close()
        self.proj = self.make_project()
        self.path, self.cur, self.sel, self.pending, self.drag = None, -1, None, None, None
        self.zoom = 1.0
        self.zoom_lbl.config(text="100%")
        self.undo.clear()
        self.redo.clear()
        self.set_dirty(False)
        self.refresh_page_list([])
        self.show_page()
        self.status.set("Closed. Import a PDF to begin.")

    new_project = close_project

    def open_project(self):
        if not self.confirm_discard():
            return
        p = filedialog.askopenfilename(filetypes=[("Tenth-line project", "*.tlp"), ("All files", "*.*")])
        if not p:
            return
        try:
            proj = core.Project.load(p)
        except Exception as ex:
            messagebox.showerror(APP, f"Could not open project:\n{ex}")
            return
        self.proj, self.path, self.sel = proj, p, None
        self.undo.clear()
        self.redo.clear()
        self.set_dirty(False)
        self.cur = 0 if proj.pages else -1
        self.refresh_page_list([self.cur] if self.cur >= 0 else [])
        self.fit_width()

    def save_project(self):
        if not self.path:
            return self.save_project_as()
        return self._save_to(self.path)

    def save_project_as(self):
        p = filedialog.asksaveasfilename(defaultextension=".tlp",
                                         filetypes=[("Tenth-line project", "*.tlp")])
        if not p:
            return False
        return self._save_to(p)

    def _save_to(self, p):
        try:
            self.proj.save(p)
        except Exception as ex:
            messagebox.showerror(APP, f"Could not save:\n{ex}")
            return False
        self.path = p
        self.set_dirty(False)
        self.status.set(f"Saved {p}")
        return True

    def import_files(self, where):
        """Import PDFs, images and/or other .tlp projects (merged into this one)."""
        exts = ["*.pdf", "*.tlp"] + [f"*{x}" for x in core.IMAGE_EXTS]
        exts += [x.upper() for x in exts]          # file dialogs on Linux are case-sensitive
        imgs = [f"*{x}" for x in core.IMAGE_EXTS]
        paths = filedialog.askopenfilenames(filetypes=[
            ("PDFs, images and projects", tuple(exts)),
            ("PDF files", ("*.pdf", "*.PDF")),
            ("Images", tuple(imgs + [x.upper() for x in imgs])),
            ("Tenth-line projects", ("*.tlp", "*.TLP")),
            ("All files", "*.*")])
        if not paths:
            return
        pos = len(self.proj.pages) if (where == "end" or self.cur < 0) else self.cur + 1
        first = pos
        self.push_undo()
        added, merged = 0, 0
        for p in paths:
            ext = os.path.splitext(p)[1].lower()
            pw = None
            while True:
                try:
                    if ext == ".tlp":
                        n = self.proj.add_project(p, insert_at=pos)
                        merged += 1
                    elif ext in core.IMAGE_EXTS:
                        n = self.proj.add_image(p, insert_at=pos)
                    else:
                        n = self.proj.add_pdf(p, password=pw, insert_at=pos)
                    pos += n
                    added += n
                    break
                except core.PasswordNeeded:
                    pw = simpledialog.askstring(APP, f"Password for {os.path.basename(p)}:", show="*")
                    if pw is None:
                        break
                except Exception as ex:
                    messagebox.showerror(APP, f"Could not import {os.path.basename(p)}:\n{ex}")
                    break
        if not added:
            self.undo.pop()
            return
        self.cur = first
        self.sel = None
        self.refresh_page_list([first])
        self.refresh_pn_panel()
        what = f"Imported {added} page(s)" + (f", including {merged} merged project(s)" if merged else "")
        if len(self.proj.pages) == added:  # first import: fit to window
            self.fit_width()
        else:
            self.show_page()
        self.status.set(what + ".")

    def export_pdf(self):
        if not self.proj.pages:
            messagebox.showinfo(APP, "There are no pages to export.")
            return
        p = filedialog.asksaveasfilename(defaultextension=".pdf", filetypes=[("PDF", "*.pdf")])
        if not p:
            return
        self.config(cursor="watch")

        def prog(i, n):
            self.status.set(f"Exporting page {i} of {n}…")
            self.update_idletasks()

        try:
            self.proj.export(p, prog)
        except Exception as ex:
            messagebox.showerror(APP, f"Export failed:\n{ex}")
            return
        finally:
            self.config(cursor="")
        self.status.set(f"Exported {p}")
        messagebox.showinfo(APP, f"Exported {len(self.proj.pages)} pages to:\n{p}")

    # --------------------------------------------------------- page list
    def page_label(self, i, e, num=None):
        s = f"{i + 1:>3}  {self.proj.sources[e.src].name}  p.{e.idx + 1}"
        if num is not None:
            s += f"  → no. {num}"
        if e.rot:
            s += f"  rot {e.rot}°"
        if e.lines:
            s += f"  [{len(e.lines)} line{'s' if len(e.lines) != 1 else ''}]"
        return s

    def selected_pages(self):
        return list(self.lb.curselection())

    def refresh_page_list(self, select=None):
        keep = self.selected_pages() if select is None else select
        self._lb_programmatic = True
        self.lb.delete(0, "end")
        nums = core.page_numbers(self.proj.pages)
        for i, e in enumerate(self.proj.pages):
            self.lb.insert("end", self.page_label(i, e, nums[i][0]))
        n = len(self.proj.pages)
        for i in keep:
            if 0 <= i < n:
                self.lb.selection_set(i)
        if 0 <= self.cur < n:
            self.lb.see(self.cur)
        self._lb_programmatic = False

    def on_page_list_select(self, _e=None):
        if self._lb_programmatic:
            return
        sel = self.selected_pages()
        if sel and sel[0] != self.cur:
            self.cur = sel[0]
            self.sel = None
            self.show_page()

    def goto(self, i):
        if 0 <= i < len(self.proj.pages):
            self.cur, self.sel = i, None
            self.refresh_page_list([i])
            self.show_page()

    def rotate_pages(self, delta):
        idxs = self.selected_pages() or ([self.cur] if self.cur >= 0 else [])
        if not idxs:
            return
        self.push_undo()
        for i in idxs:
            e = self.proj.pages[i]
            e.rot = (e.rot + delta) % 360
        self.refresh_page_list(idxs)
        self.show_page(keep_view=False)

    def move_pages(self, d):
        sel = self.selected_pages()
        if not sel:
            return
        pages = self.proj.pages
        chosen = set(sel)
        order = sorted(sel) if d < 0 else sorted(sel, reverse=True)
        self.push_undo()
        anchors = [(p.pn, p.pn_pos) for p in pages]   # numbering belongs to the position
        for i in order:
            j = i + d
            if 0 <= j < len(pages) and j not in chosen:
                pages[i], pages[j] = pages[j], pages[i]
                chosen.discard(i)
                chosen.add(j)
        for p, (a, b) in zip(pages, anchors):
            p.pn, p.pn_pos = a, b
        self.cur = min(chosen)
        self.refresh_page_list(sorted(chosen))
        self.show_page()

    def delete_pages(self):
        sel = self.selected_pages()
        if not sel:
            return
        if not messagebox.askyesno(APP, f"Remove {len(sel)} page(s) from the project?\n"
                                        "(The original PDF file is not touched.)"):
            return
        self.push_undo()
        pages = self.proj.pages
        for i in reversed(sel):
            gone = pages[i]
            del pages[i]
            if i < len(pages):             # hand the numbering to the page that takes its place
                nxt = pages[i]
                if gone.pn is not None and nxt.pn is None:
                    nxt.pn = gone.pn
                if gone.pn_pos is not None and nxt.pn_pos is None:
                    nxt.pn_pos = gone.pn_pos
        n = len(self.proj.pages)
        self.cur = min(sel[0], n - 1)
        self.sel = None
        self.refresh_page_list([self.cur] if self.cur >= 0 else [])
        self.show_page()

    # ---------------------------------------------------------- viewing
    def entry(self):
        if 0 <= self.cur < len(self.proj.pages):
            return self.proj.pages[self.cur]
        return None

    def dims(self):
        e = self.entry()
        w, h = self.proj.base_size(e)
        return w, h, e.rot

    def to_canvas(self, x, y):
        w, h, r = self.dims()
        u, v = core.base_to_display(x, y, w, h, r)
        return u * self.zoom + PAD, v * self.zoom + PAD

    def from_canvas(self, cx, cy):
        w, h, r = self.dims()
        return core.display_to_base((cx - PAD) / self.zoom, (cy - PAD) / self.zoom, w, h, r)

    def set_zoom(self, z):
        self.zoom = max(0.2, min(4.0, z))
        self.zoom_lbl.config(text=f"{round(self.zoom * 100)}%")
        self.show_page()

    def fit_width(self):
        e = self.entry()
        if not e:
            return
        w, h, r = self.dims()
        dw, _ = core.display_size(w, h, r)
        self.update_idletasks()
        cw = max(self.canvas.winfo_width(), 400)
        self.set_zoom((cw - 2 * PAD - 4) / dw)

    def show_page(self, keep_view=True):
        c = self.canvas
        c.delete("all")
        e = self.entry()
        self.photo = None
        if e is None:
            c.config(scrollregion=(0, 0, 1, 1))
            self.status.set("Import a PDF to begin.")
            self.sync_style_panel()
            self.refresh_line_list()
            return
        try:
            img = self.proj.render(e, self.zoom)
        except Exception as ex:
            messagebox.showerror(APP, f"Could not render page:\n{ex}")
            return
        self.photo = ImageTk.PhotoImage(img)
        c.create_rectangle(PAD + 3, PAD + 3, PAD + self.photo.width() + 3,
                           PAD + self.photo.height() + 3, fill="#4a4d52", outline="")
        c.create_image(PAD, PAD, anchor="nw", image=self.photo)
        c.config(scrollregion=(0, 0, self.photo.width() + 2 * PAD, self.photo.height() + 2 * PAD))
        self.redraw_overlay()
        self.sync_style_panel()
        self.refresh_line_list()
        self.refresh_pn_panel()
        self.update_status()

    def update_status(self, extra=""):
        e = self.entry()
        if e:
            self.status.set(f"Page {self.cur + 1} of {len(self.proj.pages)}   rotation {e.rot}°"
                            f"   {len(e.lines)} line(s)   {extra}")

    def refresh_col_panel(self):
        if not hasattr(self, "var_col_dist"):
            return
        prev, self._updating = self._updating, True
        e = self.entry()
        if e and e.label_col:
            w, h, r = self.dims()
            kind, d = core.column_dist(e.label_col, w, h, r)
            self.var_col_dist.set(f"{d:.1f}")
            self.var_col_dist_lbl.set("From right edge (pt)" if kind == "v" else "From bottom edge (pt)")
        else:
            self.var_col_dist.set("")
            self.var_col_dist_lbl.set("From right edge (pt)")
        self._updating = prev

    def col_guide(self, e):
        """Where the label-column guide sits on screen: ('v', x) or ('h', y)."""
        w, h, r = self.dims()
        col = e.label_col
        if col["axis"] == "x":
            u, v = core.base_to_display(col["val"], 0, w, h, r)
            return ("v", u * self.zoom + PAD) if r in (0, 180) else ("h", v * self.zoom + PAD)
        u, v = core.base_to_display(0, col["val"], w, h, r)
        return ("h", v * self.zoom + PAD) if r in (0, 180) else ("v", u * self.zoom + PAD)

    def redraw_overlay(self):
        c = self.canvas
        c.delete("ov")
        e = self.entry()
        if not e:
            return
        w, h, r = self.dims()
        z = self.zoom
        self.refresh_col_panel()
        pn = self.pn_screen()
        if pn:
            text, px, py, tw = pn
            c.create_text(px, py, text=text, fill=self.proj.pn_color, anchor="center",
                          font=("Helvetica", -max(6, round(self.proj.pn_size * z))), tags="ov")
        if e.label_col:
            kind, pos = self.col_guide(e)
            dw, dh = core.display_size(w, h, r)
            if kind == "v":
                c.create_line(pos, PAD, pos, PAD + dh * z, fill="#e0457b", dash=(6, 4), tags="ov")
            else:
                c.create_line(PAD, pos, PAD + dw * z, pos, fill="#e0457b", dash=(6, 4), tags="ov")
        for ln in e.lines:
            path = [self.to_canvas(x, y) for x, y in ln.path()]
            flat = [v for p in path for v in p]
            lw = max(1.0, ln.width * z)
            if ln is self.sel:
                c.create_line(*flat, fill="#9fcbff", width=lw + 7, capstyle="round",
                              joinstyle="round", tags="ov")
            if ln.dotted:
                on, off = core.dash_pattern(ln.width)
                for piece in core.dash_polylines(path, max(1.5, on * z), max(2.0, off * z)):
                    if len(piece) > 1:
                        c.create_line(*[v for p in piece for v in p], fill=ln.color,
                                      width=lw, capstyle="butt", tags="ov")
            else:
                c.create_line(*flat, fill=ln.color, width=lw, capstyle="butt",
                              joinstyle="round", tags="ov")
            lay = core.label_layout(ln, w, h, r, e.label_col)
            if lay:
                u, v, align = lay
                c.create_text(u * z + PAD, v * z + PAD, text=ln.label, fill=ln.color,
                              anchor="e" if align == "right" else "w",
                              font=("Helvetica", -max(6, round(ln.size * z))), tags="ov")
            if ln is self.sel:
                ctrl = [self.to_canvas(x, y) for x, y in ln.pts]
                for (x0, y0), (x1, y1) in zip(ctrl, ctrl[1:]):      # "bend here" handles
                    mx, my = (x0 + x1) / 2, (y0 + y1) / 2
                    c.create_oval(mx - 4, my - 4, mx + 4, my + 4, fill="white",
                                  outline=SEL_COLOR, width=1, tags="ov")
                rx, ry, end = self.rot_handle(ln)                    # tilt handle
                c.create_line(end[0], end[1], rx, ry, fill=SEL_COLOR, width=1, tags="ov")
                c.create_oval(rx - 6, ry - 6, rx + 6, ry + 6, fill=SEL_COLOR,
                              outline="white", width=2, tags="ov")
                for (hx, hy) in ctrl:                                # corner / end handles
                    c.create_rectangle(hx - 4, hy - 4, hx + 4, hy + 4, fill="white",
                                       outline=SEL_COLOR, width=2, tags="ov")

    # ------------------------------------------------------------ mouse
    def hit_test(self, cx, cy):
        """-> (line, part, index) with part in 'vtx', 'mid', 'body', or None."""
        e = self.entry()
        if not e:
            return None
        lines = list(reversed(e.lines))
        if self.sel in lines:                       # selected line gets first pick
            lines.remove(self.sel)
            lines.insert(0, self.sel)
        for ln in lines:
            ctrl = [self.to_canvas(x, y) for x, y in ln.pts]
            if ln is self.sel:
                rx, ry, _ = self.rot_handle(ln)
                if (cx - rx) ** 2 + (cy - ry) ** 2 <= GRAB ** 2:
                    return ln, "rot", 0
                for i, (px, py) in enumerate(ctrl):
                    if (cx - px) ** 2 + (cy - py) ** 2 <= GRAB ** 2:
                        return ln, "vtx", i
                for i in range(len(ctrl) - 1):
                    mx = (ctrl[i][0] + ctrl[i + 1][0]) / 2
                    my = (ctrl[i][1] + ctrl[i + 1][1]) / 2
                    if (cx - mx) ** 2 + (cy - my) ** 2 <= GRAB ** 2:
                        return ln, "mid", i
            else:                                   # unselected: only the two ends
                for i in (0, len(ctrl) - 1):
                    px, py = ctrl[i]
                    if (cx - px) ** 2 + (cy - py) ** 2 <= GRAB ** 2:
                        return ln, "vtx", i
        for ln in lines:
            path = [self.to_canvas(x, y) for x, y in ln.path()]
            tol = max(5, ln.width * self.zoom / 2 + 3)
            if any(self._seg_dist(cx, cy, a, b) <= tol for a, b in zip(path, path[1:])):
                return ln, "body", 0
        pn = self.pn_screen()
        if pn:                                      # page number: drag to move it
            _, px, py, tw = pn
            if abs(cx - px) <= tw / 2 + 6 and abs(cy - py) <= self.proj.pn_size * self.zoom * 0.7 + 4:
                return None, "pn", 0
        if e.label_col:
            kind, pos = self.col_guide(e)
            if abs((cx if kind == "v" else cy) - pos) <= 5:
                return None, "col", 0
        return None

    def rot_handle(self, ln):
        """Canvas position of the tilt handle: just beyond the right-hand end."""
        a = self.to_canvas(*ln.pts[0])
        b = self.to_canvas(*ln.pts[-1])
        o, end = (a, b) if b[0] >= a[0] else (b, a)
        dx, dy = end[0] - o[0], end[1] - o[1]
        L = math.hypot(dx, dy)
        ux, uy = (dx / L, dy / L) if L > 0 else (1.0, 0.0)
        return end[0] + ux * 26, end[1] + uy * 26, end

    @staticmethod
    def _seg_dist(px, py, a, b):
        ax, ay = a
        bx, by = b
        dx, dy = bx - ax, by - ay
        L2 = dx * dx + dy * dy
        t = 0 if L2 == 0 else max(0, min(1, ((px - ax) * dx + (py - ay) * dy) / L2))
        return ((px - (ax + t * dx)) ** 2 + (py - (ay + t * dy)) ** 2) ** 0.5

    @staticmethod
    def _unit(deg):
        r = math.radians(deg)
        return math.cos(r), math.sin(r)

    @staticmethod
    def _angle_of(sx, sy, ex, ey):
        du, dv = ex - sx, ey - sy
        if du < 0 or (du == 0 and dv < 0):
            du, dv = -du, -dv
        return math.degrees(math.atan2(dv, du))

    def cancel_pending(self):
        self.pending = None
        self.canvas.delete("rubber")
        self.update_status()
        return "break"

    def on_hover(self, ev):
        cx, cy = self.canvas.canvasx(ev.x), self.canvas.canvasy(ev.y)
        if self.pending:
            sx, sy = self.pending
            self._rubber([(sx, sy), (cx, cy)])
            self.update_status(f"click to finish — length {self._px_len(sx, sy, cx, cy):.0f} pt, "
                               f"angle {self._angle_of(sx, sy, cx, cy):.1f}°   (Esc cancels)")
            return
        h = self.hit_test(cx, cy)
        cur = "pencil" if self.var_mode.get() == "free" else "crosshair"
        if h:
            cur = {"vtx": "hand2", "mid": "plus", "body": "fleur", "rot": "exchange",
                   "col": "sb_h_double_arrow", "pn": "fleur"}[h[1]]
        self.canvas.config(cursor=cur)

    def on_press(self, ev):
        if not self.entry():
            return
        self.canvas.focus_set()
        cx, cy = self.canvas.canvasx(ev.x), self.canvas.canvasy(ev.y)
        mode = self.var_mode.get()
        if self.pending and mode != "click":
            self.cancel_pending()
        if self.pending:                              # second click: finish the line
            sx, sy = self.pending
            self.pending = None
            self.canvas.delete("rubber")
            if self._px_len(sx, sy, cx, cy) >= 6:
                self.push_undo()
                self._add_line([list(self.from_canvas(sx, sy)), list(self.from_canvas(cx, cy))])
            self.drag = None
            self.after_line_change()
            return
        hit = self.hit_test(cx, cy)
        if hit:
            ln, part, idx = hit
            self.sel = ln
            self.push_undo()
            self.drag = {"mode": part, "line": ln, "idx": idx, "last": (cx, cy), "moved": False}
            if part == "pn":
                self.drag["snap_pos"] = [p.pn_pos for p in self.proj.pages]
                self.drag["old_eff"] = core.page_numbers(self.proj.pages)[self.cur][1]
            if part == "vtx" and len(ln.pts) == 2:    # remember the slope so resizing keeps it
                p = self.to_canvas(*ln.pts[idx])
                o = self.to_canvas(*ln.pts[1 - idx])
                L = math.hypot(p[0] - o[0], p[1] - o[1])
                self.drag["dir"] = ((p[0] - o[0]) / L, (p[1] - o[1]) / L) if L > 0 \
                    else self._unit(self.new_angle)
        else:
            self.sel = None
            m = {"free": "free", "click": "click"}.get(mode, "new")
            self.drag = {"mode": m, "start": (cx, cy), "end": (cx, cy), "trail": [(cx, cy)]}
        self.sync_style_panel()
        self.refresh_line_list()
        self.redraw_overlay()

    def on_rclick(self, ev):
        """Right-click on a corner removes it (a line keeps at least two points)."""
        cx, cy = self.canvas.canvasx(ev.x), self.canvas.canvasy(ev.y)
        hit = self.hit_test(cx, cy)
        if hit and hit[1] == "vtx" and len(hit[0].pts) > 2:
            self.push_undo()
            del hit[0].pts[hit[2]]
            self.sel = hit[0]
            self.auto_number()
            self.after_line_change()
        return "break"

    def on_motion(self, ev):
        d = self.drag
        if not d:
            return
        cx, cy = self.canvas.canvasx(ev.x), self.canvas.canvasy(ev.y)
        free = bool(ev.state & SHIFT)
        mode = d["mode"]
        if mode in ("new", "click"):
            sx, sy = d["start"]
            if mode == "new" and not free:            # constrain to the chosen angle
                ux, uy = self._unit(self.new_angle)
                t = (cx - sx) * ux + (cy - sy) * uy
                cx, cy = sx + ux * t, sy + uy * t
            d["end"] = (cx, cy)
            self._rubber([(sx, sy), (cx, cy)])
            self.update_status(f"length {self._px_len(sx, sy, cx, cy):.0f} pt, "
                               f"angle {self._angle_of(sx, sy, cx, cy):.1f}°")
            return
        if mode == "free":
            lx, ly = d["trail"][-1]
            if (cx - lx) ** 2 + (cy - ly) ** 2 >= 9:
                d["trail"].append((cx, cy))
                self._rubber(d["trail"])
            return
        ln = d["line"]
        if mode == "pn":                    # drag the page number
            w, h, r = self.dims()
            dw, dh = core.display_size(w, h, r)
            fx = min(1.0, max(0.0, (cx - PAD) / self.zoom / dw))
            fy = min(1.0, max(0.0, (cy - PAD) / self.zoom / dh))
            core.apply_pn_position(self.proj.pages, self.cur, [fx, fy], self.var_pn_follow.get(),
                                   d["snap_pos"], d["old_eff"])
            d["moved"] = True
            self.redraw_overlay()
            return
        if mode == "col":                   # drag the label column guide
            e = self.entry()
            bx, by = self.from_canvas(cx, cy)
            e.label_col["val"] = bx if e.label_col["axis"] == "x" else by
            if self.var_fit.get():
                core.fit_lines_to_column(e, e.label_col)
            if self.var_col_follow.get():
                self.proj.propagate_label_column(self.cur, self.var_fit.get())
            d["moved"] = True
            self.redraw_overlay()
            return
        if mode == "body":
            lx, ly = d["last"]
            b0 = self.from_canvas(lx, ly)
            b1 = self.from_canvas(cx, cy)
            dx, dy = b1[0] - b0[0], b1[1] - b0[1]
            for p in ln.pts:
                p[0] += dx
                p[1] += dy
            d["last"] = (cx, cy)
        elif mode == "rot":                 # swing the line round its centre
            w, h, r = self.dims()
            a = self.to_canvas(*ln.pts[0])
            b = self.to_canvas(*ln.pts[-1])
            mx, my = (a[0] + b[0]) / 2, (a[1] + b[1]) / 2
            if (cx - mx) ** 2 + (cy - my) ** 2 > 16:
                target = self._angle_of(mx, my, cx, cy)
                if not free and abs(target) < 0.7:           # magnetic "level"
                    target = 0.0
                core.rotate_line(ln, target - core.line_angle(ln, w, h, r), w, h, r)
                self._updating = True
                self.var_angle.set(f"{core.line_angle(ln, w, h, r):.1f}")
                self._updating = False
                self.update_status(f"angle {core.line_angle(ln, w, h, r):.1f}°")
        else:
            if mode == "mid":          # first movement of a ○ handle inserts a new corner
                i = d["idx"]
                p0, p1 = ln.pts[i], ln.pts[i + 1]
                ln.pts.insert(i + 1, [(p0[0] + p1[0]) / 2, (p0[1] + p1[1]) / 2])
                d["idx"], d["mode"] = i + 1, "vtx"
            i = d["idx"]
            if len(ln.pts) == 2 and not free and "dir" in d:   # keep the slope; Shift = change it
                o = self.to_canvas(*ln.pts[1 - i])
                ux, uy = d["dir"]
                t = (cx - o[0]) * ux + (cy - o[1]) * uy
                cx, cy = o[0] + ux * t, o[1] + uy * t
            ln.pts[i][0], ln.pts[i][1] = self.from_canvas(cx, cy)
            self._updating = True
            self.var_length.set(f"{ln.length:.1f}")
            w, h, r = self.dims()
            self.var_angle.set(f"{core.line_angle(ln, w, h, r):.1f}")
            self._updating = False
        d["moved"] = True
        self.redraw_overlay()

    def _rubber(self, pts):
        self.canvas.delete("rubber")
        flat = [v for p in pts for v in p]
        if len(flat) >= 4:
            self.canvas.create_line(*flat, fill=self.defaults["color"],
                                    width=max(1.0, self.defaults["width"] * self.zoom),
                                    dash=(4, 3), tags="rubber")
        x, y = pts[0]
        self.canvas.create_oval(x - 3, y - 3, x + 3, y + 3, outline=SEL_COLOR, tags="rubber")

    def on_release(self, ev):
        d, self.drag = self.drag, None
        if not d:
            return
        self.canvas.delete("rubber")
        if d["mode"] == "new":
            (sx, sy), (ex, ey) = d["start"], d["end"]
            if self._px_len(sx, sy, ex, ey) >= 6:
                self.push_undo()
                self._add_line([list(self.from_canvas(sx, sy)), list(self.from_canvas(ex, ey))])
        elif d["mode"] == "click":
            (sx, sy), (ex, ey) = d["start"], d["end"]
            if self._px_len(sx, sy, ex, ey) >= 6:     # dragged: behaves like a free-angle drag
                self.push_undo()
                self._add_line([list(self.from_canvas(sx, sy)), list(self.from_canvas(ex, ey))])
            else:                                     # a click: wait for the end point
                self.pending = (sx, sy)
                self._rubber([(sx, sy)])
                self.update_status("click where the line ends   (Esc cancels)")
                return
        elif d["mode"] == "free":
            trail = d["trail"]
            total = sum(self._px_len(*a, *b) for a, b in zip(trail, trail[1:]))
            if total >= 6:
                self.push_undo()
                base = [self.from_canvas(x, y) for x, y in trail]
                self._add_line([list(p) for p in core.simplify(base, 1.2)])
        elif not d["moved"]:
            self.undo.pop()  # plain click: nothing changed
        else:
            self.auto_number()
        self.after_line_change()

    def _add_line(self, pts):
        ln = core.TenthLine(pts, **self.defaults)
        e = self.entry()
        e.lines.append(ln)
        self.sel = ln
        if e.label_col and self.var_fit.get():
            core.fit_lines_to_column(e, e.label_col, only=[ln])
        self.auto_number()

    def _px_len(self, x1, y1, x2, y2):
        return (((x2 - x1) ** 2 + (y2 - y1) ** 2) ** 0.5) / self.zoom

    def on_wheel(self, ev):
        up = (getattr(ev, "num", 0) == 4) or (getattr(ev, "delta", 0) > 0)
        if ev.state & CTRL:
            self.set_zoom(self.zoom * (1.1 if up else 1 / 1.1))
        elif ev.state & SHIFT:
            self.canvas.xview_scroll(-3 if up else 3, "units")
        else:
            self.canvas.yview_scroll(-3 if up else 3, "units")

    # -------------------------------------------------------- line edits
    def after_line_change(self):
        self.redraw_overlay()
        self.sync_style_panel()
        self.refresh_line_list()
        self.refresh_page_list()
        self.update_status()

    def nudge(self, du, dv, big=False):
        if not self.sel:
            return "break"
        step = (10 if big else 1) / 1.0
        w, h, r = self.dims()
        b0 = core.display_to_base(0, 0, w, h, r)
        b1 = core.display_to_base(du * step, dv * step, w, h, r)
        dx, dy = b1[0] - b0[0], b1[1] - b0[1]
        self.push_undo()
        for p in self.sel.pts:
            p[0] += dx
            p[1] += dy
        self.auto_number()
        self.redraw_overlay()
        self.refresh_line_list()
        return "break"

    def delete_line(self):
        e = self.entry()
        if e and self.sel in e.lines:
            self.push_undo()
            e.lines.remove(self.sel)
            self.sel = None
            self.auto_number()
            self.after_line_change()
        return "break"

    def copy_line_to_pages(self):
        if not self.sel:
            messagebox.showinfo(APP, "Select a line first.")
            return
        n = len(self.proj.pages)
        txt = simpledialog.askstring(
            APP, f"Copy this line (same position on the page) to which pages?\n"
                 f"e.g.  2-10, 12   or   all     (1–{n})")
        if not txt:
            return
        targets = self.parse_pages(txt, n)
        targets.discard(self.cur)
        if not targets:
            return
        self.push_undo()
        for i in sorted(targets):
            ln = self.sel
            self.proj.pages[i].lines.append(copy.deepcopy(ln))
            self.auto_number(self.proj.pages[i])
        self.refresh_page_list()
        self.status.set(f"Copied line to {len(targets)} page(s).")

    @staticmethod
    def parse_pages(txt, n):
        txt = txt.strip().lower()
        if txt in ("all", "*"):
            return set(range(n))
        out = set()
        for part in re.split(r"[,\s]+", txt):
            m = re.fullmatch(r"(\d+)(?:-(\d+))?", part)
            if m:
                a = int(m.group(1))
                b = int(m.group(2) or a)
                out.update(i - 1 for i in range(min(a, b), max(a, b) + 1) if 1 <= i <= n)
        return out

    # ---------------------------------------------------------- numbering
    def _step(self):
        try:
            return max(1, int(float(self.var_step.get())))
        except ValueError:
            return 10

    def _renumber_entry(self, e, start_line=None, skip_custom=False):
        w, h = self.proj.base_size(e)
        return core.renumber(e.lines, w, h, e.rot, self._step(), start_line, skip_custom)

    def auto_number(self, entry=None):
        """Keep numbers in step with line positions (when the tick-box is on).
        Called inside an action that already has its undo step, so Undo takes
        the line and its renumbering back together. Text labels are left alone."""
        if not self.var_auto.get():
            return
        e = entry or self.entry()
        if e and e.lines:
            self._renumber_entry(e, skip_custom=True)
            if e is self.entry():
                self.sync_style_panel()

    def number_page(self):
        e = self.entry()
        if not e or not e.lines:
            return
        self.push_undo()
        n = self._renumber_entry(e)
        if not n:
            self.undo.pop()
        self.status.set(f"Numbered {len(e.lines)} line(s) top to bottom." if n else "Already numbered.")
        self.after_line_change()

    def number_from_selected(self):
        e = self.entry()
        if not e or not self.sel:
            messagebox.showinfo(APP, "Select a line first. The lines below it will be "
                                     "numbered on from its label.")
            return
        self.push_undo()
        n = self._renumber_entry(e, self.sel)
        if not n:
            self.undo.pop()
        self.after_line_change()

    def number_all_pages(self):
        if not any(e.lines for e in self.proj.pages):
            return
        if not messagebox.askyesno(APP, "Renumber the lines on every page, each page "
                                        "starting again at the first step (e.g. 10)?"):
            return
        self.push_undo()
        for e in self.proj.pages:
            if e.lines:
                self._renumber_entry(e)
        self.after_line_change()

    # ------------------------------------------------- style/length panel
    def sync_style_panel(self):
        self._updating = True
        src = self.sel if self.sel else None
        g = (lambda k: getattr(src, k)) if src else (lambda k: self.defaults[k])
        self.var_width.set(f"{g('width'):g}")
        self.var_label.set(g("label"))
        self.var_size.set(f"{g('size'):g}")
        self.var_side.set(g("side"))
        self.var_dotted.set(g("dotted"))
        self.var_smooth.set(g("smooth"))
        self.btn_color.config(bg=g("color"), activebackground=g("color"))
        self.var_length.set(f"{src.length:.1f}" if src else "")
        self.ent_length.config(state="normal" if src else "disabled")
        if src and self.entry():
            w, h, r = self.dims()
            self.var_angle.set(f"{core.line_angle(src, w, h, r):.1f}")
        else:
            self.var_angle.set(f"{self.new_angle:.1f}")
        self._updating = False

    def read_style(self):
        try:
            return {
                "width": max(0.1, min(30.0, float(self.var_width.get()))),
                "label": self.var_label.get(),
                "size": max(3.0, min(72.0, float(self.var_size.get()))),
                "side": self.var_side.get() if self.var_side.get() in ("left", "right") else "right",
                "dotted": bool(self.var_dotted.get()),
                "smooth": bool(self.var_smooth.get()),
            }
        except ValueError:
            return None

    def apply_style(self, _e=None):
        if self._updating:
            return
        vals = self.read_style()
        if vals is None:
            return
        if self.sel:
            changed = {k: v for k, v in vals.items() if getattr(self.sel, k) != v}
            if changed:
                self.push_undo()
                for k, v in changed.items():
                    setattr(self.sel, k, v)
                self.redraw_overlay()
                self.refresh_line_list()
                self.sync_style_panel()
                # remember what was set last (a one-off label or curve isn't a preference)
                keep = {k: v for k, v in changed.items() if k in ("width", "size", "dotted", "side")}
                if keep:
                    self.defaults.update(keep)
                    self.persist()
        elif any(self.defaults[k] != v for k, v in vals.items()):
            self.defaults.update(vals)
            self.persist()

    def pick_color(self):
        cur = self.sel.color if self.sel else self.defaults["color"]
        _, hx = colorchooser.askcolor(color=cur, parent=self)
        if not hx:
            return
        if self.sel:
            self.push_undo()
            self.sel.color = hx
            self.redraw_overlay()
        self.defaults["color"] = hx
        self.persist()
        self.sync_style_panel()

    def apply_length(self, _e=None):
        if self._updating or not self.sel:
            return
        try:
            new = float(self.var_length.get())
        except ValueError:
            return
        ln = self.sel
        old = ln.length
        if new <= 0 or old == 0 or abs(new - old) < 0.05:
            return
        self.push_undo()
        # scale about the end that is further left on screen, so it stays put
        w, h, r = self.dims()
        a = core.base_to_display(*ln.pts[0], w, h, r)
        b = core.base_to_display(*ln.pts[-1], w, h, r)
        ax, ay = ln.pts[0] if a[0] <= b[0] else ln.pts[-1]
        k = new / old
        for p in ln.pts:
            p[0] = ax + (p[0] - ax) * k
            p[1] = ay + (p[1] - ay) * k
        self.redraw_overlay()
        self.refresh_line_list()

    def apply_angle(self, _e=None):
        if self._updating:
            return
        try:
            a = max(-90.0, min(90.0, float(self.var_angle.get())))
        except ValueError:
            return
        if not self.sel:
            self.new_angle = a
            return
        w, h, r = self.dims()
        delta = a - core.line_angle(self.sel, w, h, r)
        if abs(delta) < 0.005:
            return
        self.push_undo()
        core.rotate_line(self.sel, delta, w, h, r)
        self.auto_number()
        self.after_line_change()

    def align_labels(self, all_pages=False):
        """Align labels on this page (or, with all_pages, each page by its own
        line ends). With 'carry to following pages' on, this page's column is
        copied to every later page at the same distance from the right edge."""
        pages = self.proj.pages if all_pages else [self.entry()]
        pages = [e for e in pages if e and e.lines]
        if not pages:
            return
        self.push_undo()
        for e in pages:
            w, h = self.proj.base_size(e)
            core.set_label_column(e, w, h)
            if self.var_fit.get():
                core.fit_lines_to_column(e, e.label_col)
        carried = 0
        if not all_pages and self.var_col_follow.get():
            carried = self.proj.propagate_label_column(self.cur, self.var_fit.get())
        msg = f"Labels aligned on {len(pages)} page(s)"
        if carried:
            msg += f", carried to the {carried} following page(s)"
        self.status.set(msg + ". Drag the pink guide to adjust.")
        self.after_line_change()

    def _col_targets(self):
        """This page, plus the following ones when 'carry' is on."""
        pages = self.proj.pages
        return pages[self.cur:] if self.var_col_follow.get() else [self.entry()]

    def fit_toggled(self):
        """Ticking the box applies it now to already-aligned pages."""
        e = self.entry()
        if self.var_fit.get() and e and e.label_col:
            self.push_undo()
            changed = sum(core.fit_lines_to_column(p, p.label_col)
                          for p in self._col_targets() if p.label_col and p.lines)
            if changed:
                self.auto_number()
                self.after_line_change()
            else:
                self.undo.pop()

    def col_follow_toggled(self):
        """Ticking 'carry' on an aligned page carries its column forward now."""
        e = self.entry()
        if self.var_col_follow.get() and e and e.label_col:
            self.push_undo()
            self.proj.propagate_label_column(self.cur, self.var_fit.get())
            self.after_line_change()

    def apply_col_dist(self, _e=None):
        """Type an exact distance from the right edge for the label column."""
        e = self.entry()
        if self._updating or not e:
            return
        try:
            dist = float(self.var_col_dist.get())
        except ValueError:
            return
        w, h, r = self.dims()
        if e.label_col:
            kind, cur = core.column_dist(e.label_col, w, h, r)
            if abs(cur - dist) < 0.05:
                return
            gap = e.label_col.get("gap", 3.0)
        else:
            kind, gap = "v", 3.0
        self.push_undo()
        e.label_col = core.column_at(kind, dist, w, h, r, gap)
        if self.var_fit.get() and e.lines:
            core.fit_lines_to_column(e, e.label_col)
        if self.var_col_follow.get():
            self.proj.propagate_label_column(self.cur, self.var_fit.get())
        self.after_line_change()

    def release_labels(self):
        """Free the labels again on this page (and the following ones if 'carry' is on)."""
        e = self.entry()
        targets = [p for p in self._col_targets() if p.label_col]
        if e and targets:
            self.push_undo()
            for p in targets:
                p.label_col = None
            self.after_line_change()

    # ---------------------------------------------------------- page numbers
    def _build_pn_tab(self, tab):
        ttk.Label(tab, text="Page numbers", font=("TkDefaultFont", 11, "bold")).pack(anchor="w")
        ttk.Label(tab, text="Set a number on a page and every page after it carries on "
                            "counting to the end of the document.\n\nThe number sits in the "
                            "lower-right corner. Drag it on the page to put it anywhere; "
                            "the new spot follows to the end too.",
                  foreground="#555", wraplength=250, justify="left").pack(anchor="w", pady=(2, 8))
        ttk.Button(tab, text="Number pages from this page…", command=self.pn_set_here).pack(fill="x")
        ttk.Button(tab, text="Number whole document from 1", command=self.pn_whole
                   ).pack(fill="x", pady=2)
        ttk.Button(tab, text="Remove all page numbers", command=self.pn_clear).pack(fill="x")
        self.pn_info = tk.StringVar(value="")
        ttk.Label(tab, textvariable=self.pn_info, foreground="#1e5aa8", wraplength=250,
                  justify="left").pack(anchor="w", pady=6)

        self.var_pn_size = tk.StringVar(value=f"{self.settings['pn']['size']:g}")
        self.var_pn_format = tk.StringVar(value=self.settings["pn"]["format"])
        self.var_pn_preset = tk.StringVar(value="Bottom right (default)")
        self.var_pn_follow = tk.BooleanVar(value=True)
        grid = ttk.Frame(tab)
        grid.pack(fill="x")
        ttk.Label(grid, text="Size (pt)").grid(row=0, column=0, sticky="w", pady=2)
        sp = ttk.Spinbox(grid, from_=4, to=72, increment=1, width=8,
                         textvariable=self.var_pn_size, command=self.pn_text_changed)
        sp.grid(row=0, column=1, sticky="e")
        sp.bind("<Return>", self.pn_text_changed)
        sp.bind("<FocusOut>", self.pn_text_changed)
        ttk.Label(grid, text="Colour").grid(row=1, column=0, sticky="w", pady=2)
        self.btn_pn_color = tk.Button(grid, width=7, relief="groove", command=self.pick_pn_color)
        self.btn_pn_color.grid(row=1, column=1, sticky="e")
        ttk.Label(grid, text="Format ({n} = number)").grid(row=2, column=0, sticky="w", pady=2)
        en = ttk.Entry(grid, width=10, textvariable=self.var_pn_format)
        en.grid(row=2, column=1, sticky="e")
        en.bind("<Return>", self.pn_text_changed)
        en.bind("<FocusOut>", self.pn_text_changed)
        ttk.Label(grid, text="Position").grid(row=3, column=0, sticky="w", pady=2)
        cb = ttk.Combobox(grid, width=18, state="readonly", textvariable=self.var_pn_preset,
                          values=tuple(self.PN_PRESETS) + ("Custom (drag it)",))
        cb.grid(row=3, column=1, sticky="e")
        cb.bind("<<ComboboxSelected>>", lambda e: self.pn_apply_preset(self.var_pn_preset.get()))
        grid.columnconfigure(0, weight=1)
        ttk.Checkbutton(tab, text="Position follows to end of document",
                        variable=self.var_pn_follow).pack(anchor="w", pady=(6, 0))
        ttk.Label(tab, text="To reset size, format and colour to the defaults, use the "
                            "Page numbers menu.", foreground="#555", wraplength=250,
                  justify="left").pack(anchor="w", pady=(8, 0))

    PN_PRESETS = {"Bottom right (default)": "default", "Bottom centre": "bc",
                  "Bottom left": "bl", "Top right": "tr", "Top centre": "tc", "Top left": "tl"}

    def refresh_pn_panel(self):
        if not hasattr(self, "pn_info"):
            return
        self.var_pn_size.set(f"{self.proj.pn_size:g}")
        self.var_pn_format.set(self.proj.pn_format)
        self.btn_pn_color.config(bg=self.proj.pn_color, activebackground=self.proj.pn_color)
        infos = core.page_numbers(self.proj.pages)
        if 0 <= self.cur < len(infos) and infos[self.cur][0] is not None:
            n, pos = infos[self.cur]
            self.pn_info.set(f"This page is numbered {core.format_pn(self.proj.pn_format, n)}.")
            names = {v: k for k, v in self.PN_PRESETS.items()}
            self.var_pn_preset.set("Bottom right (default)" if pos is None
                                   else names.get(pos, "Custom (drag it)") if isinstance(pos, str)
                                   else "Custom (drag it)")
        elif self.proj.pages:
            self.pn_info.set("This page has no number yet.")
        else:
            self.pn_info.set("")

    def pn_screen(self):
        """(text, canvas x, canvas y, width in px) of this page's number, or None."""
        if not (0 <= self.cur < len(self.proj.pages)):
            return None
        n, pos = core.page_numbers(self.proj.pages)[self.cur]
        if n is None:
            return None
        w, h, r = self.dims()
        dw, dh = core.display_size(w, h, r)
        text = core.format_pn(self.proj.pn_format, n)
        tw = core.stringWidth(text, core.LABEL_FONT, self.proj.pn_size)
        u, v = core.pn_display_point(pos, dw, dh, self.proj.pn_size, tw)
        return text, u * self.zoom + PAD, v * self.zoom + PAD, tw * self.zoom

    def pn_set_here(self):
        if not self.entry():
            return
        infos = core.page_numbers(self.proj.pages)
        cur_n = infos[self.cur][0]
        if cur_n is None:
            prev = infos[self.cur - 1][0] if self.cur > 0 else None
            cur_n = prev + 1 if prev is not None else 1
        n = simpledialog.askinteger(
            APP, "Page number for this page.\nEvery page after it carries on from here.",
            initialvalue=cur_n, minvalue=-9999, maxvalue=99999, parent=self)
        if n is None:
            return
        self.push_undo()
        pages = self.proj.pages
        pages[self.cur].pn = n
        for e in pages[self.cur + 1:]:       # later explicit numbers would break the run
            e.pn = None
        self.after_pn_change(f"Pages {self.cur + 1}–{len(pages)} numbered from {n}.")

    def pn_whole(self):
        if not self.proj.pages:
            return
        self.push_undo()
        for e in self.proj.pages:
            e.pn = None
        self.proj.pages[0].pn = 1
        self.after_pn_change(f"All {len(self.proj.pages)} pages numbered from 1.")

    def pn_clear(self):
        if not any(e.pn is not None or e.pn_pos is not None for e in self.proj.pages):
            return
        if not messagebox.askyesno(APP, "Remove the page numbers from every page?"):
            return
        self.push_undo()
        for e in self.proj.pages:
            e.pn = e.pn_pos = None
        self.after_pn_change("Page numbers removed.")

    def pn_apply_preset(self, name):
        if not self.entry() or name not in self.PN_PRESETS:
            return
        pages = self.proj.pages
        self.push_undo()
        core.apply_pn_position(pages, self.cur, self.PN_PRESETS[name], self.var_pn_follow.get(),
                               [p.pn_pos for p in pages],
                               core.page_numbers(pages)[self.cur][1])
        self.after_pn_change(f"Page number moved: {name.lower()}.")

    def after_pn_change(self, msg=""):
        self.refresh_page_list()
        self.redraw_overlay()
        self.refresh_pn_panel()
        if msg:
            self.status.set(msg)

    def pn_text_changed(self, _e=None):
        try:
            size = max(4.0, min(72.0, float(self.var_pn_size.get())))
        except ValueError:
            return
        fmt = self.var_pn_format.get() or "{n}"
        if (size, fmt) == (self.proj.pn_size, self.proj.pn_format):
            return
        self.proj.pn_size, self.proj.pn_format = size, fmt
        self._pn_commit()

    def pick_pn_color(self):
        _, hx = colorchooser.askcolor(color=self.proj.pn_color, parent=self)
        if hx and hx != self.proj.pn_color:
            self.proj.pn_color = hx
            self._pn_commit()

    def _pn_commit(self):
        """Page-number look changed: remember it for next time and redraw."""
        self.settings["pn"] = {"size": self.proj.pn_size, "format": self.proj.pn_format,
                               "color": self.proj.pn_color}
        core.save_settings(self.settings)
        self.set_dirty()
        self.after_pn_change()

    def pn_reset_settings(self):
        f = core.FACTORY_PN
        self.proj.pn_size, self.proj.pn_format, self.proj.pn_color = f["size"], f["format"], f["color"]
        self._pn_commit()
        self.status.set("Page-number size, format and colour reset.")

    # ---------------------------------------------------- remembered style
    def reset_defaults(self):
        """Back to 16 pt label / 2 pt line etc. Applies to the selected line too."""
        self.defaults = dict(core.FACTORY_DEFAULTS)
        self.persist()
        if self.sel:
            self.push_undo()
            for k in ("width", "size", "color", "dotted", "smooth", "side"):
                setattr(self.sel, k, self.defaults[k])
            self.redraw_overlay()
            self.refresh_line_list()
        self.sync_style_panel()
        self.status.set("Style reset: label 16 pt, line 2 pt, dotted, black.")

    def angle_all(self):
        e = self.entry()
        if not e or not e.lines:
            return
        try:
            a = max(-90.0, min(90.0, float(self.var_angle.get())))
        except ValueError:
            return
        w, h, r = self.dims()
        self.push_undo()
        for ln in e.lines:
            core.rotate_line(ln, a - core.line_angle(ln, w, h, r), w, h, r)
        self.new_angle = a
        self.auto_number()
        self.status.set(f"All {len(e.lines)} line(s) on this page set to {a:g}°.")
        self.after_line_change()

    def tilt(self, delta):
        if not self.sel:
            return "break"
        self.push_undo()
        w, h, r = self.dims()
        core.rotate_line(self.sel, delta, w, h, r)
        self.auto_number()
        self.after_line_change()
        return "break"

    def level_line(self):
        self.var_angle.set("0")
        self.apply_angle()
        if not self.sel:
            self.new_angle = 0.0

    def use_angle_for_new(self):
        if not self.sel:
            messagebox.showinfo(APP, "Select a line first (or draw one with 'Click start, then "
                                     "click end'), then press this to reuse its slope.")
            return
        w, h, r = self.dims()
        self.new_angle = core.line_angle(self.sel, w, h, r)
        self.status.set(f"New dragged lines will now slope at {self.new_angle:.1f}°.  "
                        "Press Level to go back to horizontal.")

    def refresh_line_list(self):
        self.line_lb.delete(0, "end")
        e = self.entry()
        if not e:
            return
        for i, ln in enumerate(e.lines):
            self.line_lb.insert("end", f"{i + 1}.  {ln.label or '(no label)'}   {ln.length:.0f} pt")
            if ln is self.sel:
                self.line_lb.selection_set(i)

    def on_line_list_select(self, _e=None):
        e = self.entry()
        sel = self.line_lb.curselection()
        if e and sel:
            self.sel = e.lines[sel[0]]
            self.sync_style_panel()
            self.redraw_overlay()


if __name__ == "__main__":
    App().mainloop()
