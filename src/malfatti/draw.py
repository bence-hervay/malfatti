"""Drawing triangles, discs and contacts, and pixel maps over the shape triangle.

Vector pictures (matplotlib's Agg renderer, antialiased; no pyplot, no axes) are built from `Panel`s: a panel is an axes
covering a pixel box of the figure, showing a region of the plane at equal scale. Everything is
drawn in the *display orientation* of `display_frame`: A bottom-left, B bottom-right, C top.
Line widths and sizes come from `style` (px per 1000 px), scaled by the panel's `unit`. Layers
(style.Z_*): discs, then the triangle outline, then contact lines and points, then text.

Pixel maps over shape space (`ShapeRaster`) are computed pixel by pixel with numpy and written with
Pillow; the edge of the shape triangle is antialiased by exact pixel distances.
"""

from __future__ import annotations

import math
from pathlib import Path

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.collections import LineCollection, PatchCollection
from matplotlib.colors import to_rgb
from matplotlib.figure import Figure
from matplotlib.patches import Arc, Circle, Polygon
from PIL import Image

from . import style
from .discs import Packing
from .shape import SHAPE_CORNERS, Triangle, xy_to_angles

DPI = 72                     # 1 pt = 1 px, so matplotlib line widths and font sizes are in pixels


# --------------------------------------------------------------------------- display orientation

def display_frame(T: Triangle) -> np.ndarray:
    """The rotation R (2x2) taking normal-form coordinates to the display orientation.

    In normal form the outward normal of side C points at the angle 2 pi - 4 phi_B; R turns it to
    straight down, so side c = AB is horizontal at the bottom. The normal form is counterclockwise
    (side C, vertex beta, side A, vertex gamma, ...), so A is bottom-left and B bottom-right."""
    uc = T.normals[2]
    theta = -math.pi / 2 - math.atan2(uc[1], uc[0])
    c, s = math.cos(theta), math.sin(theta)
    return np.array([[c, -s], [s, c]])


def display_vertices(T: Triangle) -> np.ndarray:
    """Vertices A, B, C (3x2) in the display orientation (incircle: unit circle at the origin)."""
    return T.vertices @ display_frame(T).T


def display_packing(P: Packing):
    """Centres (n x 2, display orientation) and radii of a packing."""
    return P.centres @ display_frame(P.triangle).T, P.radii


def bounds(points, extra=0.0):
    """(xmin, xmax, ymin, ymax) of a point set, widened by `extra` on every side."""
    p = np.asarray(points, dtype=float).reshape(-1, 2)
    return (p[:, 0].min() - extra, p[:, 0].max() + extra, p[:, 1].min() - extra, p[:, 1].max() + extra)


# --------------------------------------------------------------------------- figures and panels

def figure(width: int, height: int) -> Figure:
    """An empty figure of exactly width x height pixels on the background colour (Agg canvas, no pyplot)."""
    fig = Figure(figsize=(width / DPI, height / DPI), dpi=DPI, facecolor=style.BACKGROUND)
    FigureCanvasAgg(fig)
    return fig


def save(fig: Figure, path):
    """Write the figure as an RGB PNG of exactly its pixel size."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fig.canvas.draw()
    rgba = np.asarray(fig.canvas.buffer_rgba())
    Image.fromarray(rgba[..., :3].copy()).save(path, optimize=True)
    return path


def disc_levels(centres, radii, rel_tol=1e-6):
    """Each disc's level, for its colour: the larger of
      - its generation: 0 if it touches no larger disc, else one more than the highest generation among
        the larger discs it touches (as the greedy placement fills regions: the incircle 0, a corner
        chain's j-th disc j, a gap disc one more than the deeper of its two neighbours), and
      - its distance in contacts from the largest disc (or discs, if several are equally large; a disc
        that cannot be reached that way counts as 1),
    so a disc wedged against smaller ones is not taken for a first one. Equal discs that are placed
    alike share a level."""
    C = np.asarray(centres, dtype=float).reshape(-1, 2)
    r = np.asarray(radii, dtype=float).reshape(-1)
    n = len(r)
    touch = [[j for j in range(n) if j != i and np.hypot(*(C[i] - C[j])) <= (r[i] + r[j]) * (1 + rel_tol)]
             for i in range(n)]
    gen = np.zeros(n, dtype=int)
    for i in np.argsort(-r, kind="stable"):
        larger = [j for j in touch[i] if r[j] > r[i] * (1 + rel_tol)]
        gen[i] = 1 + max(gen[j] for j in larger) if larger else 0
    dist = np.full(n, -1)
    queue = [i for i in range(n) if r[i] >= r.max() / (1 + rel_tol)] if n else []
    for i in queue:
        dist[i] = 0
    for i in queue:
        for j in touch[i]:
            if dist[j] < 0:
                dist[j] = dist[i] + 1
                queue.append(j)
    dist[dist < 0] = 1
    return np.maximum(gen, dist)


def level_colour(k):
    """The colour of a disc of level k (the last one for every deeper level)."""
    return style.DISC_LEVELS[min(k, len(style.DISC_LEVELS) - 1)]


def disc_colours(centres, radii):
    return [level_colour(k) for k in disc_levels(centres, radii)]


class Panel:
    """An axes on the pixel box (x, y, w, h) of `fig` (y measured from the top), showing the
    rectangle `view` = (xmin, xmax, ymin, ymax) of the plane at equal scale, centred, with a margin
    of `margin` * min(w, h) pixels. `unit` scales the style sizes (default: min(w, h)/1000)."""

    def __init__(self, fig, box, view, margin=style.MARGIN, unit=None):
        W, H = fig.canvas.get_width_height()
        x, y, w, h = box
        self.ax = ax = fig.add_axes((x / W, 1 - (y + h) / H, w / W, h / H))
        ax.set_axis_off()
        ax.patch.set_alpha(0.0)
        xmin, xmax, ymin, ymax = view
        self.scale = s = fit_scale(view, w, h, margin)                                   # px per unit
        cx, cy = (xmin + xmax) / 2, (ymin + ymax) / 2
        ax.set_xlim(cx - w / 2 / s, cx + w / 2 / s)
        ax.set_ylim(cy - h / 2 / s, cy + h / 2 / s)
        ax.set_aspect("equal")
        self.unit = min(w, h) / 1000 if unit is None else unit

    def px(self, size):
        """A style size (px per 1000 px) in actual pixels on this panel."""
        return size * self.unit

    # ---- primitives
    def polygon(self, vertices, colour=style.TRIANGLE, width=style.TRIANGLE_WIDTH, z=style.Z_TRIANGLE, join="miter"):
        """Closed polygon outline (width in style units)."""
        self.ax.add_patch(Polygon(np.asarray(vertices), closed=True, fill=False, edgecolor=colour,
                                  linewidth=self.px(width), joinstyle=join, zorder=z, antialiased=True,
                                  clip_on=False))

    def discs(self, centres, radii, colour=None, z=style.Z_DISCS):
        """Filled discs without outline, each in its level's colour (`disc_colours`) unless `colour` is
        given; discs below style.MIN_DISC_RADIUS actual pixels are skipped."""
        centres = np.asarray(centres, dtype=float).reshape(-1, 2)
        radii = np.asarray(radii, dtype=float).reshape(-1)
        colours = disc_colours(centres, radii) if colour is None else [colour] * len(radii)
        keep = [i for i, r in enumerate(radii) if r * self.scale >= style.MIN_DISC_RADIUS]
        self.ax.add_collection(PatchCollection([Circle(tuple(centres[i]), radii[i]) for i in keep],
                                               facecolor=[colours[i] for i in keep], edgecolor="none",
                                               linewidth=0, antialiased=True, zorder=z, clip_on=False))

    def segments(self, segs, colour=style.CONTACT_LINE, width=style.CONTACT_LINE_WIDTH, z=style.Z_CONTACT_LINES):
        """Line segments [(p, q), ...] with round caps; `width` in style units, one value or one per
        segment."""
        self.ax.add_collection(LineCollection(np.asarray(segs), colors=colour, linewidths=self.px(np.asarray(width)),
                                              capstyle="round", zorder=z, antialiased=True,
                                              clip_on=False))

    def dots(self, points, colour=style.CONTACT_POINT, radius=style.CONTACT_POINT_RADIUS, z=style.Z_CONTACT_POINTS):
        """Dots; `radius` in style units, one value or one per dot."""
        r = np.broadcast_to(self.px(np.asarray(radius, dtype=float)) / self.scale, (len(points),))
        self.ax.add_collection(PatchCollection([Circle(tuple(p), q) for p, q in zip(np.asarray(points).reshape(-1, 2), r)],
                                               facecolor=colour, edgecolor="none", linewidth=0,
                                               antialiased=True, zorder=z, clip_on=False))

    def arc(self, centre, radius, theta1, theta2, colour=style.ANGLE_ARC, width=style.ANGLE_ARC_WIDTH,
            z=style.Z_TRIANGLE):
        """Circular arc (angles in degrees, counterclockwise from theta1 to theta2)."""
        self.ax.add_patch(Arc(tuple(centre), 2 * radius, 2 * radius, theta1=theta1, theta2=theta2,
                              edgecolor=colour, linewidth=self.px(width), zorder=z, antialiased=True,
                              clip_on=False))

    def text(self, xy, s, size, colour=style.LABEL, ha="center", va="center", z=style.Z_TEXT):
        """Text (mathtext allowed) of `size` style units."""
        self.ax.text(xy[0], xy[1], s, color=colour, fontsize=self.px(size), ha=ha, va=va, zorder=z, clip_on=False,
                     math_fontfamily=style.FONT)

    # ---- composites
    def triangle(self, T: Triangle, **kw):
        """The outline of T in the display orientation (unit incircle at the origin)."""
        self.polygon(display_vertices(T), **kw)

    def packing(self, P: Packing, **kw):
        """The discs of P in the display orientation."""
        C, r = display_packing(P)
        self.discs(C, r, **kw)

    def packing_in_triangle(self, P: Packing, contacts=None):
        """The discs of P, the outline of its triangle on top of them, and optionally contact lines
        and points (as for `contacts`) on top of both."""
        self.packing(P)
        self.triangle(P.triangle)
        if contacts is not None:
            self.contacts(P, contacts)

    def contacts(self, P: Packing, contacts):
        """Contact lines (disc centre to contact point) and contact points; `contacts` as from
        Realisation.contacts or Packing.contacts (vertices 0..2 sides, 3 + i disc i). Small discs get
        thinner lines and smaller dots (style.CONTACT_*_MAX_FRACTION of their radius)."""
        R = display_frame(P.triangle)
        C = P.centres @ R.T
        r = P.radii * self.scale / self.unit                     # radii in style units
        segs, widths, pts, sizes = [], [], [], []
        for c in contacts:
            p = R @ np.asarray(c.point)
            ds = [w - 3 for w in (c.u, c.v) if w >= 3]
            pts.append(p)
            sizes.append(min(style.CONTACT_POINT_RADIUS, style.CONTACT_POINT_MAX_FRACTION * min(r[ds])))
            for i in ds:
                segs.append((C[i], p))
                widths.append(min(style.CONTACT_LINE_WIDTH, style.CONTACT_LINE_MAX_FRACTION * r[i]))
        self.segments(segs, width=widths)
        self.dots(pts, radius=sizes)

    def contact_graph(self, edges, pos, levels=None):
        """An abstract contact graph with its vertices at `pos` (see `graph_layout`): the outer triangle
        of side nodes (its edges are the corners), the contacts `edges` as edges, the nodes on top, a
        disc's node in its level's colour if `levels` (from `disc_levels`) is given."""
        self.segments([(pos[s], pos[t]) for s, t in ((0, 1), (1, 2), (0, 2))], colour=style.GRAPH_CORNER_EDGE,
                      width=style.GRAPH_CORNER_EDGE_WIDTH, z=style.Z_DISCS)
        self.segments([(pos[u], pos[v]) for u, v in edges], colour=style.GRAPH_CONTACT_EDGE,
                      width=style.GRAPH_EDGE_WIDTH, z=style.Z_TRIANGLE)
        r = self.px(style.GRAPH_NODE_RADIUS) / self.scale
        self.discs(pos[:3], np.full(3, r), colour=style.GRAPH_SIDE_NODE, z=style.Z_CONTACT_POINTS)
        nodes = pos[3:]
        colours = [style.GRAPH_DISC_NODE] * len(nodes) if levels is None else [level_colour(k) for k in levels]
        for c, col in zip(nodes, colours):
            self.discs([c], [r], colour=col, z=style.Z_CONTACT_POINTS)


def triangle_view(T: Triangle):
    """The view rectangle of a triangle in the display orientation."""
    return bounds(display_vertices(T))


def fit_scale(view, w, h, margin):
    """Pixels per unit length when `view` is fitted into a w x h panel with `margin` * min(w, h) free
    (the scale `Panel` uses)."""
    m = margin * min(w, h)
    return min((w - 2 * m) / (view[1] - view[0]), (h - 2 * m) / (view[3] - view[2]))


# --------------------------------------------------------------------------- abstract contact graphs

def graph_layout(n, edges, T: Triangle, radius=1.0) -> np.ndarray:
    """Positions (n + 3, 2) for drawing a contact graph of n discs with the contacts `edges` (vertices
    0..2 sides, 3 + i disc i) as a plane graph: side s at `radius` times its outward normal (display
    orientation), so the side nodes form the outer triangle, each on the side of the triangle it
    stands for; every disc at the average of its neighbours (Tutte's barycentric embedding: planar,
    with convex faces, when the contacts and the corners triangulate the triangle)."""
    N = n + 3
    pos = np.zeros((N, 2))
    pos[:3] = radius * T.normals @ display_frame(T).T
    adj = [set() for _ in range(N)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for s, t in ((0, 1), (1, 2), (0, 2)):
        adj[s].add(t)
        adj[t].add(s)
    inner = list(range(3, N))
    if inner:
        L = np.zeros((len(inner), len(inner)))
        b = np.zeros((len(inner), 2))
        for a, v in enumerate(inner):
            L[a, a] = len(adj[v])
            for w in adj[v]:
                if w < 3:
                    b[a] += pos[w]
                else:
                    L[a, w - 3] -= 1
        pos[3:] = np.linalg.solve(L, b)
    return pos


# --------------------------------------------------------------------------- pixel maps over shape space

class ShapeRaster:
    """The square image of shape space used by all colour maps and by the animations' left panels.

    The shape triangle (side 1, corners SHAPE_CORNERS: alpha = pi bottom-left, beta = pi bottom-right,
    gamma = pi top) is scaled to side `side` * size pixels and centred (bounding box). For every pixel
    centre: `xy` (shape-space point), `angles` (the nearest shape with all angles >= eps, for pixels on
    or outside the edge), `cover` (fraction of the pixel inside the triangle, from the exact distance)
    and `edge` (distance in pixels to the triangle's boundary)."""

    def __init__(self, size=style.MAP_SIZE, side=style.MAP_TRIANGLE, eps=1e-9):
        self.size = size
        self.L = L = side * size
        self.x0 = (size - L) / 2
        self.ybase = size / 2 + L * math.sqrt(3) / 4            # pixel row (from the top) of the bottom edge
        j, i = np.meshgrid(np.arange(size) + 0.5, np.arange(size) + 0.5)
        self.xy = np.stack([(j - self.x0) / L, (self.ybase - i) / L], axis=-1)
        bary = xy_to_angles(self.xy) / math.pi                  # (alpha, beta, gamma)/pi
        self.inside = (bary > 0).all(-1)
        b = np.clip(bary, eps, None)
        self.angles = math.pi * b / b.sum(-1, keepdims=True)
        P = self.to_pixels(SHAPE_CORNERS)                       # corners in pixel coordinates (x right, y down)
        q = np.stack([j, i], axis=-1)
        sd = np.full((size, size), np.inf)                      # signed distance, positive inside
        ud = np.full((size, size), np.inf)                      # distance to the boundary
        for k in range(3):
            a, c = P[k], P[(k + 1) % 3]
            e = c - a
            o = P[(k + 2) % 3]
            nrm = np.array([-e[1], e[0]]) / np.linalg.norm(e)
            if (o - a) @ nrm < 0:
                nrm = -nrm
            sd = np.minimum(sd, (q - a) @ nrm)
            s = np.clip(((q - a) @ e) / (e @ e), 0, 1)
            ud = np.minimum(ud, np.linalg.norm(q - (a + s[..., None] * e), axis=-1))
        self.cover = np.clip(sd + 0.5, 0, 1)
        self.edge = ud

    def to_pixels(self, xy):
        """Shape-space points (..., 2) to pixel coordinates (x right, y down)."""
        p = np.asarray(xy, dtype=float)
        return np.stack([self.x0 + self.L * p[..., 0], self.ybase - self.L * p[..., 1]], axis=-1)

    def compose(self, rgb, outline=True):
        """Image (size, size, 3) uint8: `rgb` (floats in [0, 1]) inside, the background outside,
        antialiased, with a thin outline of the shape triangle."""
        bg = np.array(to_rgb(style.BACKGROUND))
        img = bg + self.cover[..., None] * (np.asarray(rgb) - bg)
        if outline:
            w = style.SHAPE_OUTLINE_WIDTH * self.size / 1000
            a = np.clip(w / 2 + 0.5 - self.edge, 0, 1)[..., None]
            img = img + a * (np.array(to_rgb(style.SHAPE_OUTLINE)) - img)
        return np.round(np.clip(img, 0, 1) * 255).astype(np.uint8)


def save_rgb(img, path):
    """Write a uint8 RGB array as PNG."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    Image.fromarray(img).save(path, optimize=True)
    return path
