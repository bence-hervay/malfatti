"""Sweep (b): every rigid contact graph (3n contacts) for n <= 4, on a grid of triangle shapes.

For every contact type (class of contact graphs up to relabelling the sides, labelled as in
data/contact_classes.tsv) and every grid shape, find the best valid realisation (random starts at every
shape, then continuation from the neighbouring shapes; maximised over the labelled images of the type
through the S3 symmetry of the grid), and compare it with the greedy value

    G_n = 1 + (sum of the n - 1 largest t_X^(4j))      (units of the incircle area).

Expected (and found): the best type equals G_n at every shape, and the types that are never greedy
(anything other than incircle + corner chains) stay a definite margin below it. The minimum of each
such type's deficit (G_n - A)/G_n on the grid is then refined by a local search in the angles
(minima often sit on a greedy tie curve between grid points).

Output
    data/contact_graphs_n{n}.tsv             one row per shape: i j k (angles pi (i, j, k)/N), greedy, then
                                             the best area of every type (column = label, empty if none found)
    data/contact_graphs_n{n}_min_radius.tsv  the same layout: the smallest radius (relative to the inradius)
                                             in the realisation of the best area
    data/contact_graphs_summary.tsv
Usage
    uv run python scripts/sweep_contact_graphs.py [--N 60] [--n 1 2 3 4] [--starts 16] [--seed 0] [--out data/]
    (N = 90 is about 2.5 times slower)
"""

import argparse
import math
import time
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

from malfatti.graphs import contact_classes
from malfatti.packings import chain_area
from malfatti.realise import best_class_realisation, realisations, realise_on_grid
from malfatti.shape import Triangle, grid_neighbours, grid_permutation, shape_grid

DATA = Path(__file__).resolve().parents[1] / "data"
TIE = 1e-11          # relative tolerance for "equal to the greedy value"


def pct(x):
    return f"{x:.4%}" if abs(x) > 1e-9 else f"{x:.1e}"


def sweep(n, N, starts, seed):
    pts = shape_grid(N)
    tris = [Triangle.from_angles(*(math.pi * p / N)) for p in pts]
    nbrs = grid_neighbours(pts)
    G = np.array([chain_area(T.t, n) for T in tris])
    classes = contact_classes(n)
    area = np.full((len(classes), len(pts)), -np.inf)
    rmin = np.full((len(classes), len(pts)), np.nan)
    for c, cls in enumerate(classes):
        t0 = time.time()
        rep, Z = realise_on_grid(cls.graph, tris, nbrs, starts=starts, seed=seed + 1000 * n + c)
        rep = np.where(np.isnan(rep), -np.inf, rep)
        rep_rmin = np.exp(Z[:, 2 * n:]).min(1)         # nan where nothing was found
        for p, _ in cls.images:                        # image p at shape Q = representative at Q o p
            perm = grid_permutation(pts, p)
            better = rep[perm] > area[c]
            area[c] = np.where(better, rep[perm], area[c])
            rmin[c] = np.where(better, rep_rmin[perm], rmin[c])
        print(f"  n={n} type {cls.label:5s} realised at {np.isfinite(area[c]).mean():6.1%} of shapes "
              f"({time.time() - t0:.0f}s)  {cls.description}", flush=True)
    return pts, G, classes, area, rmin


def write_tsv(out, n, N, pts, G, classes, area, rmin):
    paths = [out / f"contact_graphs_n{n}.tsv", out / f"contact_graphs_n{n}_min_radius.tsv"]
    for path, table, first in ((paths[0], area, ["greedy"]), (paths[1], rmin, [])):
        with open(path, "w") as f:
            f.write("\t".join(["i", "j", "k"] + first + [c.label for c in classes]) + "\n")
            for q, p in enumerate(pts):
                vals = ["" if not np.isfinite(a) else f"{a:.15g}" for a in table[:, q]]
                f.write("\t".join([str(x) for x in p] + [f"{G[q]:.15g}"] * len(first) + vals) + "\n")
    return paths


def refine(cls, n, angles0, seed=0):
    """Local minimum of the deficit (G_n - A)/G_n of a type, from a grid shape (Nelder-Mead in the angles).

    A follows the best labelled image at the start, warm-started from the previous solution; at the end
    the deficit is recomputed over all images with many random starts."""
    T0 = Triangle.from_angles(*angles0)
    best = None
    for _, g in cls.images:
        rs = realisations(g, T0, starts=32, seed=seed)
        if rs and (best is None or rs[0].area > best[1].area):
            best = (g, rs[0])
    if best is None:
        return None
    g, r0 = best
    guess = [(r0.packing.centres, r0.packing.radii)]

    def f(x):
        a, b = x
        if min(a, b, math.pi - a - b) <= 1e-3:
            return 1.0
        T = Triangle.from_angles(a, b)
        rs = realisations(g, T, starts=4, seed=seed, guesses=guess)
        if not rs:
            return 1.0
        guess[0] = (rs[0].packing.centres, rs[0].packing.radii)
        G = chain_area(T.t, n)
        return (G - rs[0].area) / G

    res = minimize(f, angles0[:2], method="Nelder-Mead", options={"xatol": 1e-9, "fatol": 1e-13, "maxiter": 400})
    T = Triangle.from_angles(*res.x)
    r = best_class_realisation(cls, T, starts=64, seed=seed)
    G = chain_area(T.t, n)
    return (G - r.area) / G, np.degrees(T.angles)


def summarise(n, N, pts, G, classes, area, rmin):
    deg = lambda q: "(" + ", ".join(f"{180 * x / N:.0f}" for x in pts[q]) + ") deg"
    best = area.max(0)
    rel = (best - G) / G
    rows = [(n, "shapes", len(pts)), (n, "types", len(classes)),
            (n, "max (best - greedy)/greedy", f"{rel.max():.3e}"),
            (n, "min (best - greedy)/greedy", f"{rel.min():.3e}"),
            (n, "types ever best", " ".join(c.label for k, c in enumerate(classes)
                                           if (area[k] >= G * (1 - TIE)).any()))]
    deficit = (G[None, :] - area) / G[None, :]
    refined = {}
    for k, c in enumerate(classes):
        q = int(np.argmin(deficit[k]))
        realised = f"realised at {np.isfinite(area[k]).mean():.1%} of shapes"
        rows.append((n, f"type {c.label} min deficit on the grid",
                     f"{pct(deficit[k, q])} at {deg(q)}; {realised}; {c.description}"))
        if c.chain_allocation is None:
            refined[k] = refine(c, n, math.pi * pts[q] / N)
            if refined[k] is not None:
                d, ang = refined[k]
                rows.append((n, f"type {c.label} min deficit refined",
                             f"{pct(d)} at ({', '.join(f'{x:.4f}' for x in ang)}) deg"))
    other = [k for k, c in enumerate(classes) if c.chain_allocation is None]
    if other:
        d = deficit[other].min(0)
        q = int(np.argmin(d))
        k = other[int(np.argmin(deficit[other, q]))]
        rows.append((n, "margin of the best non-chain type on the grid",
                     f"{pct(d[q])} (type {classes[k].label}) at {deg(q)}"))
        k = min((k for k in refined if refined[k] is not None), key=lambda k: refined[k][0])
        d, ang = refined[k]
        rows.append((n, "margin of the best non-chain type refined",
                     f"{pct(d)} (type {classes[k].label}) at ({', '.join(f'{x:.4f}' for x in ang)}) deg"))
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--N", type=int, default=60, help="grid: angles pi (i, j, k)/N")
    ap.add_argument("--n", type=int, nargs="+", default=[1, 2, 3, 4])
    ap.add_argument("--starts", type=int, default=16, help="random starts per shape and class")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", type=Path, default=DATA, help="output directory (default: data/)")
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    summary = [("n", "quantity", "value"), ("-", "grid N", a.N), ("-", "random starts", a.starts)]
    t0 = time.time()
    for n in a.n:
        res = sweep(n, a.N, a.starts, a.seed)
        print("wrote", *write_tsv(a.out, n, a.N, *res))
        summary += summarise(n, a.N, *res)
    with open(a.out / "contact_graphs_summary.tsv", "w") as f:
        f.writelines("\t".join(map(str, r)) + "\n" for r in summary)
    for r in summary:
        print(*r, sep="\t")
    print(f"runtime: {time.time() - t0:.0f} s")     # printed only, so that the summary file is reproducible


if __name__ == "__main__":
    main()
