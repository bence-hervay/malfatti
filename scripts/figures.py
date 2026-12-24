"""The static figures in figures/, and the numbers behind them in data/: one subcommand per figure (or "all").

    notation              triangle ABC, its incircle, the names of vertices, sides and angles
    shape-space           the triangle of angle triples, with a small triangle drawn at grid points
    chains                corner chains of discs with radii t^2, t^4, ... (and, second file, the gap discs)
    packings              the optimal (= greedy) packings, n = 1..4, for a few triangle shapes
    contact-graph-example one packing with its contacts, next to its contact graph drawn as a plane graph
    contact-graphs        every contact type, n = 1..4, realised in the equilateral triangle; for n = 4
                          also every labelled graph, and every type in a shape where its discs are large
    malfatti              Malfatti circles against the greedy packing (equilateral, and a sharp isosceles)
    density               density of the optimal packing over shape space, n = 1..4 (pixel maps)
    regions               where each greedy arrangement is optimal, n = 2..4 (pixel maps)
    sixteen               the optimal packing of 16 discs in one triangle, with its contacts (also the picture on the website)
    proof-cost            CPU hours for the Lean proofs with up to 16 discs, on a logarithmic scale

Output (figures/)
    notation.png, shape-space.png, chains.png, chains-gap.png, packings.png, contact-graph-example.png,
    contact-graphs-n1.png .. contact-graphs-n4.png, contact-graphs-n4-shapes.png, contact-graphs-n4-all.png,
    density-n1.png .. density-n4.png, regions-n2.png .. regions-n4.png (1024 x 1024),
    malfatti-equilateral.png, malfatti-sharp.png, sixteen.png, proof-cost.png
Output (data/), also printed
    density.tsv                   largest density of the optimal packing, n = 1..4
    regions.tsv                   area fractions of the greedy arrangement types, n = 2..4
    region_boundaries.tsv         how far the region boundaries bend away from straight lines
    contact_graphs_n4_shapes.tsv  the shapes used in contact-graphs-n4-shapes.png
Input
    data/contact_graphs_n4.tsv, data/contact_graphs_n4_min_radius.tsv (scripts/sweep_contact_graphs.py),
    for contact-graphs-n4-shapes.png only;
    data/proof_cost.tsv, for proof-cost.png only (written by hand: measured, or estimated from the measured parts).

The contact types are drawn in the order of their labels (data/contact_classes.tsv). Colours, widths,
sizes and the layout come from src/malfatti/style.py. Fixed orientation: A bottom-left, B bottom-right,
C top; shape space with the corner alpha = pi bottom-left, beta = pi bottom-right, gamma = pi top.
Every packing is checked (inside the triangle, no overlaps) before it is drawn.

Usage
    uv run python scripts/figures.py all
    uv run python scripts/figures.py notation chains [--out figures/] [--data data/]
"""

from __future__ import annotations

import argparse
import csv
import math
import time
from pathlib import Path

import numpy as np
from matplotlib import colormaps
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Circle, Polygon
from PIL import Image
from scipy.optimize import minimize

from malfatti import draw, style
from malfatti.discs import Packing
from malfatti.draw import Panel, ShapeRaster, display_vertices
from malfatti.graphs import contact_classes
from malfatti.maps import area_fractions, boundary_straightness, density_values, exact_fractions, region_image
from malfatti.packings import CORNER_SIDES, corner_disc, gap_disc, greedy, incircle, malfatti_packing, optimum
from malfatti.realise import realisations
from malfatti.shape import SHAPE_CORNERS, Triangle, angles_to_xy, xy_to_angles

ROOT = Path(__file__).resolve().parents[1]
FIGURES, DATA = ROOT / "figures", ROOT / "data"

NOTATION_SHAPE = (50, 72)            # alpha, beta in degrees (gamma = 58); also used by `chains`
SHAPE_SPACE_N = 6                    # shape-space grid: angles pi (i, j, k)/N, i, j, k >= 1
PACKING_SHAPES = ((60, 60, 60), (90, 35, 55), (30, 40, 110), (80, 80, 20))
"""Equilateral, right, obtuse, sharp isosceles (degrees). Optimal arrangements for n = 3: 1+1+0,
1+1+0, 1+1+0, 2+0+0; for n = 4: 1+1+1, 2+1+0, 2+1+0, 3+0+0."""
MALFATTI_SHARP_APEX = 10.0           # degrees, at C (Eves: the ratio tends to 2 as the apex angle -> 0)
SIXTEEN_SHAPE = (50, 96)             # alpha, beta in degrees (gamma = 34): the 17th disc is 12% smaller than the 16th
REGIONS_N = 1000                     # area fractions: centroid rule on the N^2 triangles of the N-subdivision


def checked(P: Packing) -> Packing:
    """P, after checking that it is a packing (inside, no overlaps)."""
    assert P.is_valid(1e-9), P
    return P


def write_tsv(path: Path, header, rows):
    """A tab-separated table with a header line."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as f:
        f.writelines("\t".join(map(str, r)) + "\n" for r in [header, *rows])
    print(f"  wrote {path}")


def deg(angles) -> str:
    """'(a, b, c) deg' for radians."""
    return "(" + ", ".join(f"{math.degrees(a):.4f}" for a in angles) + ") deg"


def row_layout(views, height, gap, margin):
    """Boxes (x, y, w, h) for panels in one row, all at the same scale, `height` px high (without the
    outer margin); returns (boxes, total width, total height)."""
    hs = [v[3] - v[2] for v in views]
    s = height / max(hs)
    boxes, x = [], margin
    for v in views:
        w = (v[1] - v[0]) * s
        boxes.append((x, margin, w, height))
        x += w + gap
    return boxes, x - gap + margin, height + 2 * margin


# --------------------------------------------------------------------------- notation

def fig_notation(out: Path, data: Path):
    """Triangle ABC with its incircle; A, B, C at the vertices, a, b, c on the sides, alpha, beta,
    gamma in the angles (with arcs)."""
    T = Triangle.from_degrees(*NOTATION_SHAPE)
    V = display_vertices(T)
    labels = []                                                 # (position, text, relative size)
    arcs = []
    names_v, names_s, names_a = ("A", "B", "C"), ("a", "b", "c"), (r"\alpha", r"\beta", r"\gamma")
    for k in range(3):
        v = V[k]
        out_dir = v / np.linalg.norm(v)                         # from the incentre through the vertex
        labels.append((v + 0.30 * out_dir, f"${names_v[k]}$", 1.0))
        a, b = V[(k + 1) % 3], V[(k + 2) % 3]                   # side opposite vertex k
        mid = (a + b) / 2
        labels.append((mid + 0.24 * mid / np.linalg.norm(mid), f"${names_s[k]}$", 1.0))
        X = T.angles[k]                                         # arc from the next vertex to the previous
        d1, d2 = a - v, b - v
        th1, th2 = math.degrees(math.atan2(d1[1], d1[0])), math.degrees(math.atan2(d2[1], d2[0]))
        tip = 1 / math.sin(X / 2) - 1                           # distance from the vertex to the incircle
        arcs.append((v, 0.78 * tip, th1, th2))
        labels.append((v - out_dir * 0.52 * tip, f"${names_a[k]}$", 0.9))
    view = draw.bounds(np.concatenate([V, [p for p, _, _ in labels]]), extra=0.2)
    H = style.NOTATION_HEIGHT
    W = round(H * (view[1] - view[0]) / (view[3] - view[2]))
    fig = draw.figure(W, H)
    p = Panel(fig, (0, 0, W, H), view, margin=0.0, unit=style.NOTATION_UNIT)
    p.discs([(0.0, 0.0)], [1.0])
    p.triangle(T)
    for c, r, th1, th2 in arcs:
        p.arc(c, r, th1, th2)
    for pos, s, rel in labels:
        p.text(pos, s, style.LABEL_SIZE * rel)
    draw.save(fig, out / "notation.png")


# --------------------------------------------------------------------------- shape space

def _sat_overlap(P, Q, gap):
    """Whether two convex polygons come closer than `gap` (separating axis test on their edges)."""
    for poly in (P, Q):
        for k in range(len(poly)):
            e = poly[(k + 1) % len(poly)] - poly[k]
            n = np.array([-e[1], e[0]]) / np.linalg.norm(e)
            a, b = P @ n, Q @ n
            if a.max() + gap <= b.min() or b.max() + gap <= a.min():
                return False
    return True


def shape_space_layout(N, gap):
    """The grid shapes pi (i, j, k)/N (i, j, k >= 1), their points in shape space, their incentres
    relative to the centre of their bounding box (display orientation, unit inradius) and their
    vertices relative to it; and the largest common inradius rho (in shape-space units) for which every
    drawing, centred on its point, stays inside the shape triangle and no two come closer than `gap`."""
    pts = [(i, j, N - i - j) for i in range(1, N) for j in range(1, N - i)]
    centres, incentres, polys = [], [], []
    for p in pts:
        V = display_vertices(Triangle.from_angles(*(math.pi * np.array(p) / N)))
        mid = (V.min(0) + V.max(0)) / 2
        incentres.append(-mid)
        polys.append(V - mid)
        centres.append(angles_to_xy(math.pi * np.array(p) / N))
    near = [(a, b) for a in range(len(pts)) for b in range(a + 1, len(pts))
            if np.linalg.norm(centres[a] - centres[b]) < 2.5 / N]

    def fits(rho):
        P = [c + rho * v for c, v in zip(centres, polys)]
        if any((xy_to_angles(q) <= 0).any() for q in P):
            return False
        return not any(_sat_overlap(P[a], P[b], gap) for a, b in near)

    lo, hi = 0.0, 1.0 / N
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if fits(mid) else (lo, mid)
    return pts, np.array(centres), np.array(incentres), np.array(polys), lo


def shape_space_panel(fig, S):
    """A panel on the whole S x S figure in shape-space coordinates, placed as in the pixel maps."""
    L = style.MAP_TRIANGLE * S
    x0, ybase = (S - L) / 2, S / 2 + L * math.sqrt(3) / 4
    view = (-x0 / L, (S - x0) / L, -(S - ybase) / L, ybase / L)
    return Panel(fig, (0, 0, S, S), view, margin=0.0, unit=S / 1000), L


def fig_shape_space(out: Path, data: Path):
    """The shape triangle with, at the grid points pi (i, j, k)/N, a small drawing of the triangle with
    those angles (all with the same incircle, centred on the point), and the corner labels."""
    S = style.SHAPE_SPACE_SIZE
    fig = draw.figure(S, S)
    p, L = shape_space_panel(fig, S)
    _, centres, incentres, polys, rho = shape_space_layout(SHAPE_SPACE_N, gap=style.SHAPE_SPACE_SPACING / L)
    p.polygon(SHAPE_CORNERS, colour=style.SHAPE_OUTLINE, width=style.SHAPE_OUTLINE_WIDTH)
    p.discs(centres + rho * incentres, np.full(len(centres), rho))
    # Round joins: a mitred 30-degree corner would stick out (w/2)/sin(15 deg) = 3.9 w/2 past its vertex,
    # and two such tips facing each other bridge the SHAPE_SPACE_SPACING gap.
    for c, V in zip(centres, polys):
        p.polygon(c + rho * V, width=style.MINI_TRIANGLE_WIDTH, join="round")
    G = SHAPE_CORNERS.mean(0)
    for P, s in zip(SHAPE_CORNERS, (r"$\alpha$", r"$\beta$", r"$\gamma$")):
        d = (P - G) / np.linalg.norm(P - G)
        p.text(P + 0.05 * d, s, style.CORNER_LABEL_SIZE)
    draw.save(fig, out / "shape-space.png")


# --------------------------------------------------------------------------- corner chains

def single_panel(T: Triangle, height, unit, margin=style.MARGIN):
    """A figure with one panel fitted to the triangle, `margin` * height free on every side."""
    view = draw.triangle_view(T)
    m = margin * height
    W = round((height - 2 * m) * (view[1] - view[0]) / (view[3] - view[2]) + 2 * m)
    fig = draw.figure(W, height)
    return fig, Panel(fig, (0, 0, W, height), view, margin=margin, unit=unit)


def fig_chains(out: Path, data: Path):
    """The triangle of the notation figure with its incircle and the three corner chains (radii
    t_X^2, t_X^4, ... until they are below a pixel); second file: the same plus the six gap discs
    t_X^2/(1 + t_X)^2, each touching a side through X, the incircle and the first chain disc at X."""
    T = Triangle.from_degrees(*NOTATION_SHAPE)
    chains = [incircle()] + [corner_disc(T, X, j) for X in range(3) for j in range(1, 40)
                             if T.t[X] ** (2 * j) > 1e-5]          # far below a pixel
    gaps = [gap_disc(T, s, incircle(), corner_disc(T, X, 1)) for X in range(3) for s in CORNER_SIDES[X]]
    for name, discs in (("chains.png", chains), ("chains-gap.png", chains + gaps)):
        P = checked(Packing(T, tuple(discs)))
        fig, p = single_panel(T, style.CHAINS_HEIGHT, style.CHAINS_UNIT)
        p.packing_in_triangle(P)
        draw.save(fig, out / name)


# --------------------------------------------------------------------------- optimal packings

def fig_packings(out: Path, data: Path):
    """Rows n = 1, 2, 3, 4; columns the shapes of PACKING_SHAPES; each cell the optimal packing
    (incircle + the best allocation of corner-chain discs, = the greedy packing). Every triangle is
    drawn as high as the row (unless that would make it too wide), on a common baseline."""
    h, gap, vgap, margin = (style.PACKINGS_ROW_HEIGHT, style.PACKINGS_COLUMN_GAP, style.PACKINGS_ROW_GAP,
                            style.PACKINGS_MARGIN)
    shapes = [Triangle.from_degrees(*s) for s in PACKING_SHAPES]
    views = [draw.triangle_view(T) for T in shapes]
    scale = [min(h / (v[3] - v[2]), style.PACKINGS_MAX_WIDTH * h / (v[1] - v[0])) for v in views]
    sizes = [((v[1] - v[0]) * s, (v[3] - v[2]) * s) for v, s in zip(views, scale)]
    W = round(sum(w for w, _ in sizes) + gap * (len(shapes) - 1) + 2 * margin)
    H = round(4 * h + 3 * vgap + 2 * margin)
    fig = draw.figure(W, H)
    for row, n in enumerate((1, 2, 3, 4)):
        x, base = margin, margin + row * (h + vgap) + h
        for T, v, (w, ht) in zip(shapes, views, sizes):
            P = checked(optimum(T, n))
            assert abs(P.area - greedy(T, n).area) < 1e-12
            p = Panel(fig, (x, base - ht, w, ht), v, margin=0.0, unit=style.PACKINGS_UNIT)
            p.packing_in_triangle(P)
            x += w + gap
    draw.save(fig, out / "packings.png")


# --------------------------------------------------------------------------- contact graphs

def class_realisation(cls, T):
    """The largest valid realisation in T over the labelled images of a class, choosing among equal
    areas (the images in the equilateral triangle are congruent) the one whose discs sit highest, then
    furthest left (display orientation), for a uniform look. None if nothing valid is found."""
    best, key = None, None
    for _, g in cls.images:
        rs = realisations(g, T, starts=64, seed=0)
        if not rs:
            continue
        r = rs[0]
        C, rad = draw.display_packing(r.packing)
        w = rad ** 2
        k = (round(r.area, 9), round(float(w @ C[:, 1]), 6), round(-float(w @ C[:, 0]), 6))
        if key is None or k > key:
            best, key = r, k
    return best


def contact_panel_size():
    """(width, height) of one panel of contact-graphs-n*.png: the equilateral triangle's proportions."""
    v = draw.triangle_view(Triangle.equilateral())
    w = style.CONTACT_PANEL_WIDTH
    return w, round(w * (v[3] - v[2]) / (v[1] - v[0]))


def contact_grid(rs, path: Path):
    """One panel per realisation (discs, triangle outline, contact lines and points), each fitted to
    its triangle, style.CONTACT_COLUMNS per row, in the given order."""
    cw, ch = contact_panel_size()
    gap, margin = style.CONTACT_GAP, style.CONTACT_MARGIN
    cols = min(style.CONTACT_COLUMNS, len(rs))
    rows = math.ceil(len(rs) / cols)
    fig = draw.figure(cols * cw + (cols - 1) * gap + 2 * margin, rows * ch + (rows - 1) * gap + 2 * margin)
    for k, r in enumerate(rs):
        assert r.packing.is_valid(1e-9) and len(r.contacts) == 3 * r.graph.n
        i, j = divmod(k, cols)
        p = Panel(fig, (margin + j * (cw + gap), margin + i * (ch + gap), cw, ch),
                  draw.triangle_view(r.packing.triangle), margin=style.CONTACT_PANEL_MARGIN, unit=style.CONTACT_UNIT)
        p.packing_in_triangle(r.packing, r.contacts)
    draw.save(fig, path)


def read_sweep(path: Path):
    """A sweep table (scripts/sweep_contact_graphs.py): grid triples (M, 3) and {column: values (M,)}."""
    with open(path) as f:
        rows = list(csv.reader(f, delimiter="\t"))
    head, body = rows[0], rows[1:]
    ijk = np.array([[int(x) for x in r[:3]] for r in body])
    cols = {h: np.array([float(r[c]) if r[c] else np.nan for r in body]) for c, h in enumerate(head) if c >= 3}
    return ijk, cols


def shapes_for_types(n, data: Path):
    """For each contact type with n discs: the grid shape of the sweep at which its smallest disc, in
    the best realisation found there, is drawn largest in a panel of contact-graphs-n{n}-shapes.png
    (smallest radius times the scale at which the triangle fits the panel). Returns
    {label: (grid triple, angles, smallest radius, area)} from data/contact_graphs_n{n}*.tsv."""
    try:
        ijk, area = read_sweep(data / f"contact_graphs_n{n}.tsv")
        ijk2, rmin = read_sweep(data / f"contact_graphs_n{n}_min_radius.tsv")
    except FileNotFoundError as e:
        raise SystemExit(f"{e.filename} is missing: run scripts/sweep_contact_graphs.py first") from e
    assert (ijk == ijk2).all()
    cw, ch = contact_panel_size()
    tris = [Triangle.from_angles(*(math.pi * p / p.sum())) for p in ijk]
    scale = np.array([draw.fit_scale(draw.triangle_view(T), cw, ch, style.CONTACT_PANEL_MARGIN) for T in tris])
    out = {}
    for cls in contact_classes(n):
        drawn = np.nan_to_num(rmin[cls.label] * scale, nan=-1.0)
        q = int(np.argmax(drawn))
        out[cls.label] = (tuple(int(x) for x in ijk[q]), tris[q].angles, rmin[cls.label][q], area[cls.label][q])
    return out


def fig_contact_graph_example(out: Path, data: Path):
    """contact-graph-example.png: left, the incircle with one corner disc in each corner (contact type
    4.011) in the equilateral triangle, with its contacts; right, its contact graph: the sides as the
    outer triangle of nodes, the discs as nodes inside, the contacts as edges. No text."""
    T = Triangle.equilateral()
    P = checked(optimum(T, 4))
    contacts = P.contacts(1e-9)
    edges = P.contact_edges(1e-9)
    assert len(edges) == 12
    pos = draw.graph_layout(P.n, edges, T, radius=2.0)
    h, gap = style.EXAMPLE_HEIGHT, style.EXAMPLE_GAP
    views = [draw.triangle_view(T), draw.bounds(pos)]
    m = style.MARGIN * h
    widths = [round((h - 2 * m) * (v[1] - v[0]) / (v[3] - v[2]) + 2 * m) for v in views]
    fig = draw.figure(sum(widths) + gap, h)
    left = Panel(fig, (0, 0, widths[0], h), views[0], unit=style.EXAMPLE_UNIT)
    left.packing_in_triangle(P, contacts)
    right = Panel(fig, (widths[0] + gap, 0, widths[1], h), views[1], unit=style.EXAMPLE_UNIT)
    right.contact_graph(edges, pos, levels=draw.disc_levels(P.centres, P.radii))
    draw.save(fig, out / "contact-graph-example.png")


def fig_contact_graphs(out: Path, data: Path):
    """contact-graphs-n{n}.png: every contact type realised in the equilateral triangle, in the order of
    the labels, CONTACT_COLUMNS per row, with contact lines (disc centre to contact point) and contact
    points. contact-graphs-n4-shapes.png: the same for n = 4, each type in the shape of
    `shapes_for_types`. contact-graphs-n4-all.png: all 68 labelled graphs for n = 4, types in label
    order (a type is never split over two rows, extra space between types)."""
    T = Triangle.equilateral()
    report = []
    for n in (1, 2, 3, 4):
        rs = []
        for cls in contact_classes(n):
            r = class_realisation(cls, T)
            assert r is not None, f"type {cls.label} has no valid realisation in the equilateral triangle"
            report.append((cls.label, r.area, r.packing.radii.min(), r.margin, r.residual))
            rs.append(r)
        contact_grid(rs, out / f"contact-graphs-n{n}.png")
    for label, a, rmin, m, res in report:
        print(f"  {label} in the equilateral triangle: area {a:.9f}, smallest radius {rmin:.4f}, "
              f"margin {m:.3g}, residual {res:.1e}")

    # n = 4, each type in its own shape
    shapes = shapes_for_types(4, data)
    rs, rows = [], []
    for cls in contact_classes(4):
        ijk, angles, rmin, area = shapes[cls.label]
        r = class_realisation(cls, Triangle.from_angles(*angles))
        assert r is not None, f"type {cls.label} not realised at {deg(angles)}"
        if abs(r.area - area) > 1e-9 * area or abs(r.packing.radii.min() - rmin) > 1e-6 * rmin:
            print(f"  note: {cls.label} at {deg(angles)}: area {r.area:.12f} (sweep {area:.12f}), "
                  f"smallest radius {r.packing.radii.min():.6f} (sweep {rmin:.6f})")
        rs.append(r)
        rows.append((cls.label, *ijk, *(f"{math.degrees(a):.1f}" for a in angles), f"{r.packing.radii.min():.6f}",
                     f"{r.area:.12f}"))
        print(f"  {cls.label} drawn at {deg(angles)}: smallest radius {r.packing.radii.min():.4f}")
    contact_grid(rs, out / "contact-graphs-n4-shapes.png")
    write_tsv(data / "contact_graphs_n4_shapes.tsv",
              ("type", "i", "j", "k", "alpha_deg", "beta_deg", "gamma_deg", "smallest_radius", "area"), rows)

    # all labelled graphs for n = 4
    v = draw.triangle_view(T)
    cw2 = style.CONTACT_ALL_PANEL_WIDTH
    ch2 = round(cw2 * (v[3] - v[2]) / (v[1] - v[0]))
    g2, cgap, per_row, margin = (style.CONTACT_ALL_GAP, style.CONTACT_ALL_TYPE_GAP, style.CONTACT_ALL_PER_ROW,
                                 style.CONTACT_MARGIN)
    rows, cur = [], []
    for cls in contact_classes(4):
        if cur and sum(len(c.images) for c in cur) + len(cls.images) > per_row:
            rows.append(cur)
            cur = []
        cur.append(cls)
    rows.append(cur)
    row_w = lambda row: sum(len(c.images) for c in row) * (cw2 + g2) - g2 + (len(row) - 1) * (cgap - g2)
    W = max(row_w(row) for row in rows) + 2 * margin
    H = len(rows) * ch2 + (len(rows) - 1) * cgap + 2 * margin
    fig = draw.figure(W, H)
    for i, row in enumerate(rows):
        x = margin + (W - 2 * margin - row_w(row)) / 2
        for cls in row:
            for _, g in cls.images:
                rs = realisations(g, T, starts=64, seed=0)
                assert rs and rs[0].packing.is_valid(1e-9), f"labelled graph of type {cls.label} not realised"
                p = Panel(fig, (x, margin + i * (ch2 + cgap), cw2, ch2), v, margin=style.CONTACT_PANEL_MARGIN,
                          unit=style.CONTACT_ALL_UNIT)
                p.packing_in_triangle(rs[0].packing, rs[0].contacts)
                x += cw2 + g2
            x += cgap - g2
    draw.save(fig, out / "contact-graphs-n4-all.png")
    print(f"  contact-graphs-n4-all: rows {[[c.label for c in row] for row in rows]}")


# --------------------------------------------------------------------------- Malfatti against greedy

def fig_malfatti(out: Path, data: Path):
    """Malfatti circles (left) and the greedy = optimal packing of 3 discs (right), same scale:
    in the equilateral triangle and in the isosceles triangle with a sharp apex at C.
    (The numbers are also in data/history.tsv, from scripts/history.py.)"""
    b = (180 - MALFATTI_SHARP_APEX) / 2
    for name, T, height in (("malfatti-equilateral.png", Triangle.equilateral(), style.MALFATTI_HEIGHTS[0]),
                            ("malfatti-sharp.png", Triangle.from_degrees(b, b, MALFATTI_SHARP_APEX),
                             style.MALFATTI_HEIGHTS[1])):
        M, G = checked(malfatti_packing(T)), checked(greedy(T, 3))
        assert abs(G.area - optimum(T, 3).area) < 1e-12
        v = draw.bounds(display_vertices(T), extra=0.12)
        boxes, W, H = row_layout([v, v], height, gap=height * style.MALFATTI_GAP,
                                 margin=height * style.MALFATTI_MARGIN)
        fig = draw.figure(round(W), round(H))
        for box, P in zip(boxes, (M, G)):
            p = Panel(fig, box, v, margin=0.0, unit=style.MALFATTI_UNIT)
            p.packing_in_triangle(P)
        draw.save(fig, out / name)
        print(f"  {name}: Malfatti {M.area:.6f}, greedy {G.area:.6f}, ratio {G.area / M.area:.6f}")


# --------------------------------------------------------------------------- pixel maps over shape space

def largest_density(n, angles0):
    """The largest density of the optimal packing of n discs near `angles0` (Nelder-Mead in two angles)."""
    def f(x):
        a = np.array([x[0], x[1], math.pi - x[0] - x[1]])
        return 1.0 if (a <= 0).any() else -float(density_values(a, n))

    res = minimize(f, angles0[:2], method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-16, "maxiter": 5000})
    return -res.fun, np.array([res.x[0], res.x[1], math.pi - res.x[0] - res.x[1]])


def fig_density(out: Path, data: Path):
    """density-n{n}.png: the density of the optimal packing at every pixel of shape space. Each map is
    scaled to its own maximum and stretched by style.DENSITY_GAMMA, so that the structure near the
    maximum shows (the density tends to 0 at the degenerate boundary). data/density.tsv: the largest
    density, refined from the best pixel (angles sorted: the density does not depend on the labels),
    the best pixel itself, and the density in the equilateral triangle."""
    R = ShapeRaster()
    cmap = colormaps[style.DENSITY_CMAP]
    lo, hi = style.DENSITY_RANGE
    rows = []
    eq = np.full(3, math.pi / 3)
    for n in (1, 2, 3, 4):
        d = density_values(R.angles, n)
        dmax = d[R.inside].max()
        k = np.unravel_index(np.argmax(np.where(R.inside, d, -1)), d.shape)
        rgb = cmap(lo + (hi - lo) * np.clip(d / dmax, 0, 1) ** style.DENSITY_GAMMA)[..., :3]
        draw.save_rgb(R.compose(rgb), out / f"density-n{n}.png")
        best, a = largest_density(n, R.angles[k])
        a = np.sort(a)[::-1]
        de = float(density_values(eq, n))
        rows.append((n, f"{best:.10f}", *(f"{math.degrees(x):.4f}" for x in a), f"{dmax:.10f}",
                     *(f"{math.degrees(x):.2f}" for x in R.angles[k]), f"{de:.10f}"))
        print(f"  n = {n}: largest density {best:.10f} at {deg(a)} (best pixel: {dmax:.10f} at "
              f"{deg(R.angles[k])}); equilateral {de:.10f}")
    write_tsv(data / "density.tsv",
              ("n", "max_density", "alpha_deg", "beta_deg", "gamma_deg", "max_density_pixels",
               "pixel_alpha_deg", "pixel_beta_deg", "pixel_gamma_deg", "equilateral_density"), rows)


def fig_regions(out: Path, data: Path):
    """regions-n{n}.png: one colour per greedy arrangement type (keyed by its longest corner chain),
    with the boundaries between the labelled arrangements drawn. data/regions.tsv: the area fractions
    of the types (centroid rule on REGIONS_N^2 triangles; for n = 3, 4 also by quadrature);
    data/region_boundaries.tsv: how far the n = 3, 4 boundaries bend away from straight lines in the
    shape triangle."""
    R = ShapeRaster()
    for n in (2, 3, 4):
        draw.save_rgb(region_image(R, n), out / f"regions-n{n}.png")
    exact, err = exact_fractions()
    rows = []
    for n in (2, 3, 4):
        types, _ = area_fractions(n, REGIONS_N)
        for k, v in types.items():
            ex = exact.get(n, {}).get(k)
            rows.append((n, k, f"{v:.8f}", "" if ex is None else f"{ex:.10f}"))
        print(f"  n = {n}, centroid rule N = {REGIONS_N}: " + ", ".join(f"{k} {v:.5%}" for k, v in types.items()))
    for n, fr in exact.items():
        print(f"  n = {n}, quadrature (error estimate {err:.0e}): "
              + ", ".join(f"{k} {v:.6%}" for k, v in fr.items()))
    write_tsv(data / "regions.tsv", ("n", "type", f"fraction_centroid_rule_N{REGIONS_N}", "fraction_quadrature"),
              rows)
    rows = []
    for name, rel, px in boundary_straightness(R.L):
        rows.append((name, f"{rel:.6f}", f"{px:.3f}"))
        print(f"  {name}: max distance from the chord {rel:.3%} of its length = {px:.2f} px at {R.size} px")
    write_tsv(data / "region_boundaries.tsv",
              ("boundary", "max_distance_over_chord", f"max_distance_px_at_{R.size}"), rows)


def fig_sixteen(out: Path, data: Path):
    """sixteen.png: the optimal packing of 16 discs in the triangle SIXTEEN_SHAPE, with its 48 contacts. One colour for
    each depth (draw.disc_levels). The lines and points of the contacts are as large as their disc allows: their widths are
    fixed fractions of the radius (for a point, of the smaller disc). Drawn larger and scaled down."""
    size, k = style.SIXTEEN_SIZE, 2
    T = Triangle.from_angles(*map(math.radians, SIXTEEN_SHAPE))
    P = checked(greedy(T, 16))
    centres, radii = draw.display_packing(P)
    fig = draw.figure(k * size, k * size)
    panel = Panel(fig, (0, 0, k * size, k * size), draw.triangle_view(T), margin=style.SIXTEEN_MARGIN)
    for c, r, level in zip(centres, radii, draw.disc_levels(centres, radii)):
        panel.ax.add_patch(Circle(c, r, facecolor=style.SIXTEEN_COLOURS[level], edgecolor="none", zorder=style.Z_DISCS))
    panel.triangle(T, width=style.SIXTEEN_TRIANGLE_WIDTH)
    for contact in P.contacts():
        point = draw.display_frame(T) @ np.array(contact.point)
        discs = [v - 3 for v in (contact.u, contact.v) if v >= 3]
        for i in discs:
            half = style.SIXTEEN_LINE * radii[i] / 2
            d = (point - centres[i]) / np.linalg.norm(point - centres[i])
            side = half * np.array([-d[1], d[0]])
            panel.ax.add_patch(Polygon([centres[i] + side, point + side, point - side, centres[i] - side],
                                       facecolor=style.CONTACT_LINE, edgecolor="none", zorder=style.Z_CONTACT_LINES))
            panel.ax.add_patch(Circle(centres[i], half, facecolor=style.CONTACT_LINE, edgecolor="none",
                                      zorder=style.Z_CONTACT_LINES))
        panel.ax.add_patch(Circle(point, style.SIXTEEN_POINT * min(radii[i] for i in discs), facecolor=style.CONTACT_POINT,
                                  edgecolor="none", zorder=style.Z_CONTACT_POINTS))
    draw.save(fig, out / "sixteen.png")
    with Image.open(out / "sixteen.png") as im:
        im.resize((size, size), Image.LANCZOS).save(out / "sixteen.png", optimize=True)


def fig_proof_cost(out: Path, data: Path):
    """proof-cost.png: vCPU hours to check all cores for n discs, by Lean's kernel and with native_decide, from
    data/proof_cost.tsv. Filled dots are measured, open ones estimated."""
    with open(data / "proof_cost.tsv") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    w, h = style.COST_SIZE
    fig = plt.figure(figsize=(w / 100, h / 100), dpi=100, facecolor=style.BACKGROUND)
    ax = fig.add_axes((0.1, 0.11, 0.86, 0.83), facecolor=style.BACKGROUND)
    for kind, colour in style.COST_COLOURS.items():
        mine = [(int(r["n"]), float(r["vcpu_hours"]), r["how"]) for r in rows if r["checked_by"] == kind]
        ax.plot([n for n, _, _ in mine], [y for _, y, _ in mine], color=colour, lw=2.8, zorder=2)
        for n, y, how in mine:
            ax.plot(n, y, "o", ms=13, mfc=colour if how == "measured" else style.BACKGROUND, mec=colour, mew=2.8, zorder=3)
        n, y, _ = mine[-1]
        ax.annotate(f"{y:.3g} h", (n, y), xytext=(-16, 4), textcoords="offset points", ha="right", va="bottom",
                    color=style.LABEL, fontsize=19)
    ax.set_yscale("log")
    ax.set_ylim(3e-4, 1.5e3)
    ax.set_xlim(4.5, 16.5)
    ax.set_xticks(range(5, 17))
    ax.set_yticks([10.0 ** k for k in range(-3, 4)], ["0.001", "0.01", "0.1", "1", "10", "100", "1,000"])
    ax.minorticks_off()
    ax.grid(axis="y", color=style.COST_GRID, lw=1)
    ax.set_axisbelow(True)
    ax.tick_params(colors=style.COST_AXES, labelsize=17, length=0, pad=9)
    for side in ax.spines.values():
        side.set_visible(False)
    ax.set_xlabel("discs", color=style.LABEL, fontsize=19, labelpad=8)
    ax.set_title("vCPU hours", color=style.LABEL, fontsize=19, loc="left", x=-0.085, pad=14)
    keys = [Line2D([], [], color=c, lw=2.8, marker="o", ms=13, label=label)
            for c, label in zip(style.COST_COLOURS.values(), ("Lean's kernel", "native_decide"))]
    keys.append(Line2D([], [], color="none", marker="o", ms=13, mfc="none", mec=style.COST_AXES, mew=2.8, label="estimated"))
    ax.legend(handles=keys, loc="upper left", bbox_to_anchor=(0.015, 0.99), frameon=False, labelcolor=style.LABEL,
              fontsize=19, labelspacing=0.7, handlelength=2.2)
    fig.savefig(out / "proof-cost.png", facecolor=style.BACKGROUND)
    plt.close(fig)


# --------------------------------------------------------------------------- registry

FIGS = {
    "notation": fig_notation,
    "shape-space": fig_shape_space,
    "chains": fig_chains,
    "packings": fig_packings,
    "contact-graph-example": fig_contact_graph_example,
    "contact-graphs": fig_contact_graphs,
    "malfatti": fig_malfatti,
    "density": fig_density,
    "regions": fig_regions,
    "sixteen": fig_sixteen,
    "proof-cost": fig_proof_cost,
}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("figures", nargs="+", choices=[*FIGS, "all"], help="which figures to make")
    ap.add_argument("--out", type=Path, default=FIGURES, help="output directory (default: figures/)")
    ap.add_argument("--data", type=Path, default=DATA, help="data directory (default: data/)")
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    names = list(FIGS) if "all" in a.figures else a.figures
    for name in names:
        t0 = time.time()
        FIGS[name](a.out, a.data)
        print(f"{name}: {time.time() - t0:.1f} s")


if __name__ == "__main__":
    main()
