"""figures/certificate-cells.png: the certificates for four discs that are not stacked, one column per contact graph up to
the names of the sides: the contact graph, and the cells of its certificates over the whole shape space, coloured by how
much less area than the greedy discs the certificate proves in the cell.

The certificates cover the shapes phi_0 >= phi_1 >= phi_2 only; the other five parts of a map are the certificates for the
same graph with the sides renamed.

Usage: uv run python lean/generators/general/figure_cells.py
"""
import itertools
import math
import warnings
from pathlib import Path

import numpy as np
from matplotlib import colormaps
from matplotlib.collections import PolyCollection

import checker as C
from certify import Certifier
from malfatti import draw, style
from malfatti.shape import SHAPE_CORNERS, Triangle, angles_to_xy
from triangulations import compile_graph, incircle, search, stacked

N = 4
OUT = Path(__file__).resolve().parents[3] / "figures" / "certificate-cells.png"
PANEL, GAP, LOSS_MAX = 480, 24, 0.5


def renamed(th, perm):
    """The leaf of the search for the triangulation `th` with side s renamed to perm[s]."""
    odd = sum(perm[a] > perm[b] for a, b in itertools.combinations(range(3), 2)) % 2
    f = lambda v: perm[v] if v < 3 else v
    third = {((f(b), f(a)) if odd else (f(a), f(b))): f(c) for a, b, c in th}
    name, faces, todo = {0: 0, 1: 1, 2: 2}, [], [(0, 1), (1, 2), (2, 0)]
    old = {0: 0, 1: 1, 2: 2}
    while todo:
        (u, v), rest = todo[0], todo[1:]
        w0 = third[old[u], old[v]]
        if w0 not in name:
            name[w0] = len(name)
            old[name[w0]] = w0
        w = name[w0]
        faces = [(u, v, w), (v, w, u), (w, u, v)] + faces
        known = {(a, b) for a, b, _ in faces}
        todo = [d for d in [(w, v), (u, w)] + rest if d not in known and d not in {(1, 0), (2, 1), (0, 2)}]
    return tuple(faces)


def cells(tree, qs=C.ROOT):
    if tree[0] == "leaf":
        yield qs, tree[1]
        return
    a, b, c = qs
    mid = lambda p, q: tuple((x + y) // 2 for x, y in zip(p, q))
    e = tree[1]
    l, r = [((a, b, mid(b, c)), (a, mid(b, c), c)), ((a, b, mid(a, c)), (mid(a, c), b, c)),
            ((a, mid(a, b), c), (mid(a, b), b, c))][e]
    yield from cells(tree[2], l)
    yield from cells(tree[3], r)


def loss(cert):
    """1 - (bound for the area of the packing) / (area of the gasket discs), the average over the vertices."""
    out = []
    for k in range(3):
        bound = sum(math.exp(4 * (x - C.OFF) / C.S) for x in cert["sup"][k][:N])
        gasket = sum(math.exp(-4 * C.code_log(cert["lam"], cert["g"], c)[k] / C.S) for c in cert["codes"])
        out.append(1 - bound / gasket)
    return sum(out) / 3


def main():
    warnings.filterwarnings("ignore")
    leaves = [tuple(th) for th in search(N) if not stacked(N, th)]
    perms = list(itertools.permutations(range(3)))
    types, seen = [], set()
    for th in leaves:
        if th not in seen:
            types.append(th)
            seen |= {renamed(th, p) for p in perms}
    trees = {th: Certifier(N, compile_graph(N, th), incircle(N, th)).tree() for th in leaves}
    fig = draw.figure(len(types) * PANEL + (len(types) + 1) * GAP, 2 * PANEL + 3 * GAP)
    cmap = colormaps[style.DENSITY_CMAP]
    for k, th in enumerate(types):
        x0 = GAP + k * (PANEL + GAP)
        edges = sorted({(min(u, v), max(u, v)) for u, v, _ in th if max(u, v) >= 3})
        pos = draw.graph_layout(N, edges, Triangle.equilateral(), radius=2.0)
        draw.Panel(fig, (x0, GAP, PANEL, PANEL), draw.bounds(pos)).contact_graph(edges, pos)
        polygons, colours = [], []
        for s in perms:                       # phi_{s[0]} >= phi_{s[1]} >= phi_{s[2]}
            inverse = [s.index(X) for X in range(3)]
            for qs, cert in cells(trees[renamed(th, inverse)]):
                phi = np.array([[q[inverse[X]] for X in range(3)] for q in qs]) * math.pi / C.W
                polygons.append(angles_to_xy(math.pi - 4 * phi))
                colours.append(cmap(min(loss(cert) / LOSS_MAX, 1.0)))
        panel = draw.Panel(fig, (x0, PANEL + 2 * GAP, PANEL, PANEL), draw.bounds(SHAPE_CORNERS))
        panel.ax.add_collection(PolyCollection(polygons, facecolors=colours, edgecolors=style.BACKGROUND, linewidths=0.7))
        panel.polygon(SHAPE_CORNERS)
        print(k, len(polygons), "cells; smallest loss", min(loss(c) for s in perms
              for _, c in cells(trees[renamed(th, [s.index(X) for X in range(3)])])))
    draw.save(fig, OUT)


if __name__ == "__main__":
    main()
