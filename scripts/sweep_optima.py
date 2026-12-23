"""The empirical optimum of n discs over a grid of shapes: the best realisation of every rigid contact
graph (every triangulation of the triangle with n discs inside, see malfatti.graphs), against the
literal greedy packing.

An optimal packing has 3n contacts and its contact graph is one of these triangulations (the README,
"Contact graphs"), so the best valid realisation over all of them is the optimum, as far as the solver
finds every realisation. Each contact type (class up to relabelling the sides) is realised on the grid
with random starts and continuation (malfatti.realise.realise_on_grid), and its six relabellings are
read off by permuting the grid. The greedy packing is a valid packing too, so it is always a candidate:
a missed realisation can only hide a packing better than the greedy one, never invent one.

Output
    data/optima_n{n}.tsv   one row per shape: i j k (angles pi (i, j, k)/N); greedy (area, in incircles);
                           greedy_type (index into contact_classes(n)); best (largest area found over all
                           types, at least the greedy one); best_type; gain = (best - greedy)/greedy;
                           found_greedy_type = 1 if the solver also found the greedy packing's own type
                           with at least the greedy area (a check of the solver's coverage)
    data/optima_summary.tsv
Checkpoints (one file per contact type) go to --checkpoint, so an interrupted run resumes.

Usage
    uv run python scripts/sweep_optima.py [--n 3 4 5 6] [--N 60] [--starts 16] [--seed 0] [--out data/]
                                          [--checkpoint DIR]
"""

import argparse
import math
import time
from pathlib import Path

import numpy as np

from malfatti.graphs import class_of, contact_classes
from malfatti.packings import CORNER_SIDES, greedy
from malfatti.realise import realise_on_grid
from malfatti.shape import Triangle, grid_neighbours, grid_permutation, shape_grid

DATA = Path(__file__).resolve().parents[1] / "data"
BEATS = 1e-7         # relative margin for "better than the greedy packing" (feasibility tolerance is 1e-9)


def greedy_edges(P):
    """The 3n contacts of a greedy packing, from the regions its discs were placed in
    (vertices 0..2 the sides, 3 + i disc i)."""
    E = []
    for i, reg in enumerate(P.info["regions"]):
        v = 3 + i
        if reg[0] == "start":
            E += [(0, v), (1, v), (2, v)]
        elif reg[0] == "corner":
            _, X, parent, _ = reg
            E += [(s, v) for s in CORNER_SIDES[X]] + [(3 + parent, v)]
        elif reg[0] == "gap":
            _, s, p, q = reg
            E += [(s, v), (3 + p, v), (3 + q, v)]
        else:
            _, p, q, w = reg
            E += [(3 + p, v), (3 + q, v), (3 + w, v)]
    return E


class GreedyTyper:
    """The literal greedy packing of n discs and the index of its contact type, cached by recipe."""

    def __init__(self, n):
        self.n, self.classes, self.cache = n, contact_classes(n), {}

    def __call__(self, T):
        P = greedy(T, self.n)
        key = tuple(P.info["regions"])
        if key not in self.cache:
            cls = class_of(greedy_edges(P), self.n)
            self.cache[key] = next(k for k, c in enumerate(self.classes) if c is cls or c.graph.faces == cls.graph.faces)
        return float(np.sum(np.square(P.radii))), self.cache[key]


def sweep(n, N, starts, seed, ckpt: Path):
    pts = shape_grid(N)
    tris = [Triangle.from_angles(*(math.pi * p / N)) for p in pts]
    nbrs = grid_neighbours(pts)
    classes = contact_classes(n)
    typer = GreedyTyper(n)
    G, gtype = map(np.array, zip(*(typer(T) for T in tris)))
    area = np.full((len(classes), len(pts)), -np.inf)
    t_all = time.time()
    for c, cls in enumerate(classes):
        f = ckpt / f"n{n}_N{N}_s{starts}_seed{seed}_type{c:03d}.npy"
        if f.exists():
            area[c] = np.load(f)
            continue
        t0 = time.time()
        rep, _ = realise_on_grid(cls.graph, tris, nbrs, starts=starts, seed=seed + 1000 * n + c)
        rep = np.where(np.isnan(rep), -np.inf, rep)
        for p, _ in cls.images:                        # image p at shape Q = representative at Q o p
            area[c] = np.maximum(area[c], rep[grid_permutation(pts, p)])
        np.save(f, area[c])
        print(f"  n={n} N={N} type {c + 1}/{len(classes)} realised at {np.isfinite(area[c]).mean():6.1%} of "
              f"shapes ({time.time() - t0:.0f} s, {time.time() - t_all:.0f} s so far)", flush=True)
    return pts, G, gtype, area


def summarise(n, N, starts, pts, G, gtype, area):
    best_found = area.max(0)
    best = np.maximum(best_found, G)
    btype = np.where(best_found > G * (1 + BEATS), area.argmax(0), gtype)
    gain = (best - G) / G
    own = area[gtype, np.arange(len(pts))]
    found = own >= G * (1 - 1e-9)
    deg = lambda q: "(" + ", ".join(f"{180 * x / N:.1f}" for x in pts[q]) + ") deg"
    q = int(np.argmax(gain))
    rows = [(n, "grid N, shapes, random starts", f"{N}, {len(pts)}, {starts}"),
            (n, "shapes where some packing beats the greedy one by more than 1e-7", f"{(gain > BEATS).sum()}"),
            (n, "largest gain over the greedy packing", f"{gain[q]:.3e} at {deg(q)}"),
            (n, "greedy types (indices into contact_classes)", " ".join(map(str, sorted(set(gtype.tolist()))))),
            (n, "best types", " ".join(map(str, sorted(set(btype.tolist()))))),
            (n, "shapes where the solver missed the greedy packing's own type", f"{(~found).sum()}")]
    return best, btype, gain, found, rows


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--n", type=int, nargs="+", default=[3, 4, 5, 6])
    ap.add_argument("--N", type=int, default=60, help="grid: angles pi (i, j, k)/N")
    ap.add_argument("--starts", type=int, default=16, help="random starts per shape and contact type")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", type=Path, default=DATA, help="output directory (default: data/)")
    ap.add_argument("--checkpoint", type=Path, default=Path(".optima-checkpoints"))
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    a.checkpoint.mkdir(parents=True, exist_ok=True)
    summary = []
    for n in a.n:
        t0 = time.time()
        pts, G, gtype, area = sweep(n, a.N, a.starts, a.seed, a.checkpoint)
        best, btype, gain, found, rows = summarise(n, a.N, a.starts, pts, G, gtype, area)
        path = a.out / f"optima_n{n}.tsv"
        with open(path, "w") as f:
            f.write("i\tj\tk\tgreedy\tgreedy_type\tbest\tbest_type\tgain\tfound_greedy_type\n")
            f.writelines(f"{p[0]}\t{p[1]}\t{p[2]}\t{G[q]:.15g}\t{gtype[q]}\t{best[q]:.15g}\t{btype[q]}\t"
                        f"{gain[q]:.3e}\t{int(found[q])}\n" for q, p in enumerate(pts))
        print("wrote", path, f"({time.time() - t0:.0f} s)")
        summary += rows
        for r in rows:
            print(*r, sep="\t")
    path = a.out / "optima_summary.tsv"         # rows of the n not run this time are kept
    old = [ln.rstrip("\n").split("\t") for ln in path.read_text().splitlines()[1:]] if path.exists() else []
    rows = sorted([r for r in old if int(r[0]) not in a.n] + [list(map(str, r)) for r in summary],
                  key=lambda r: int(r[0]))      # stable: the order of quantities within each n is kept
    with open(path, "w") as f:
        f.writelines("\t".join(r) + "\n" for r in [("n", "quantity", "value"), *rows])


if __name__ == "__main__":
    main()
