"""Sweep (a): the literal greedy packing against the best chain allocation, n = 1..6.

The greedy (incircle, then always the largest disc that fits, see malfatti.packings.greedy) is run
on a grid of shapes and on random shapes, and compared with

    chain_n = 1 + (sum of the n - 1 largest t_X^(4j)),

the incircle plus the best allocation of n - 1 corner-chain discs. For n <= 4 the two agree (the
greedy never takes a gap disc); from n = 5 on the greedy sometimes takes the gap disc
t_X^2/(1 + t_X)^2 between the incircle and the first chain disc, and then beats every chain allocation.
Whether the greedy takes a gap disc is read off the kinds of its discs; whether it beats the chains
is (greedy - chain)/chain > 1e-12; the summary reports both and the shapes where they disagree.

Output
    data/greedy_vs_chains.tsv   one row per shape: i j k (angles pi (i, j, k)/N); type_n = greedy chain
                                counts per corner alpha+beta+gamma (plus gap discs) for n = 2..6;
                                dev_le4 = max over n <= 4 of |greedy - chain|; greedy_n, chain_n for n = 5, 6
    data/greedy_vs_chains_summary.tsv
Usage
    uv run python scripts/sweep_greedy.py [--N 180] [--random 100000] [--seed 0] [--out data/]
"""

import argparse
import math
import time
from pathlib import Path

import numpy as np

from malfatti.packings import chain_area, greedy
from malfatti.shape import Triangle, shape_grid

DATA = Path(__file__).resolve().parents[1] / "data"
NMAX = 6


def greedy_profile(T):
    """For n = 1..NMAX (the greedy is a prefix process): greedy areas, chain areas, type strings
    (chain discs per corner alpha+beta+gamma, then the other discs by kind), and the numbers of gap
    discs and of triple discs among the first n greedy discs."""
    P = greedy(T, NMAX)
    regions = P.info["regions"]
    kinds = [d.kind for d in P.discs]
    areas = np.cumsum(P.radii ** 2)
    chains = [chain_area(T.t, n) for n in range(1, NMAX + 1)]
    types = []
    for n in range(1, NMAX + 1):
        m = [0, 0, 0]
        other = {}
        for reg in regions[1:n]:
            if reg[0] == "corner":
                m[reg[1]] += 1
            else:
                other[reg[0]] = other.get(reg[0], 0) + 1
        types.append("+".join(map(str, m)) + "".join(f" {v} {k}" for k, v in sorted(other.items())))
    gaps = np.array([kinds[:n].count("gap") for n in range(1, NMAX + 1)])
    triples = np.array([kinds[:n].count("triple") for n in range(1, NMAX + 1)])
    return areas, np.array(chains), types, gaps, triples


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--N", type=int, default=180, help="grid: angles pi (i, j, k)/N")
    ap.add_argument("--random", type=int, default=100000, help="extra random shapes (uniform in the angles)")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", type=Path, default=DATA, help="output directory (default: data/)")
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    t0 = time.time()

    pts = shape_grid(a.N)
    rows, dev, gain, gaps, triples = [], [], [], [], []
    for p in pts:
        T = Triangle.from_angles(*(math.pi * p / a.N))
        g, c, types, ng, nt = greedy_profile(T)
        dev.append(np.abs(g - c)[:4].max())
        gain.append((g - c) / c)
        gaps.append(ng)
        triples.append(nt)
        rows.append([*map(str, p), *types[1:], f"{dev[-1]:.1e}",
                     f"{g[4]:.15g}", f"{c[4]:.15g}", f"{g[5]:.15g}", f"{c[5]:.15g}"])
    with open(a.out / "greedy_vs_chains.tsv", "w") as f:
        f.write("\t".join(["i", "j", "k"] + [f"type_{n}" for n in range(2, NMAX + 1)]
                          + ["dev_le4", "greedy_5", "chain_5", "greedy_6", "chain_6"]) + "\n")
        f.writelines("\t".join(r) + "\n" for r in rows)
    dev, gain, gaps, triples = np.array(dev), np.array(gain), np.array(gaps), np.array(triples)

    rng = np.random.default_rng(a.seed)
    rdev, rgain, rgaps, rtriples = [], [], [], []
    for w in rng.dirichlet([1, 1, 1], size=a.random):
        if w.min() < 1e-9:
            continue
        T = Triangle.from_angles(*(math.pi * w))
        g, c, _, ng, nt = greedy_profile(T)
        rdev.append(np.abs(g - c)[:4].max())
        rgain.append((g - c) / c)
        rgaps.append(ng)
        rtriples.append(nt)
    rdev, rgain, rgaps, rtriples = np.array(rdev), np.array(rgain), np.array(rgaps), np.array(rtriples)

    deg = lambda q: "(" + ", ".join(f"{180 * x / a.N:.1f}" for x in pts[q]) + ") deg"
    eq = [q for q, p in enumerate(pts) if len(set(p)) == 1]
    summary = [("grid N", a.N), ("grid shapes", len(pts)), ("random shapes", len(rdev)),
               ("n <= 4: max |greedy - chain| on the grid", f"{dev.max():.2e}"),
               ("n <= 4: max |greedy - chain| on random shapes", f"{rdev.max():.2e}"),
               ("n <= 4: shapes where the greedy takes a gap or triple disc (grid, random)",
                (f"{int((gaps[:, :4] + triples[:, :4]).sum(1).astype(bool).sum())}, "
                 f"{int((rgaps[:, :4] + rtriples[:, :4]).sum(1).astype(bool).sum())}")),
               (f"n <= {NMAX}: shapes where the greedy takes a triple disc (grid, random)",
                f"{int(triples.any(1).sum())}, {int(rtriples.any(1).sum())}")]
    for n in (5, 6):
        k = n - 1
        took, rtook = gaps[:, k] > 0, rgaps[:, k] > 0
        win, rwin = gain[:, k] > 1e-12, rgain[:, k] > 1e-12
        q = int(np.argmax(gain[:, k]))
        disagree = f"n = {n}: shapes where it takes a gap disc but does not beat the chains, or the reverse"
        best = f"greedy discs per corner alpha+beta+gamma: {rows[q][3 + n - 2]}"
        summary += [(f"n = {n}: greedy takes a gap disc on (grid)", f"{took.mean():.2%} of shapes"),
                    (f"n = {n}: greedy takes a gap disc on (random)", f"{rtook.mean():.2%} of shapes"),
                    (f"n = {n}: greedy beats every chain allocation on (grid, random)",
                     f"{win.mean():.2%}, {rwin.mean():.2%} of shapes"),
                    (f"{disagree} (grid, random)", f"{int((took != win).sum())}, {int((rtook != rwin).sum())}"),
                    (f"n = {n}: max (greedy - chain)/chain", f"{gain[q, k]:.4%} at {deg(q)}, {best}")]
        if eq:
            summary.append((f"n = {n}: equilateral",
                            f"greedy discs per corner {rows[eq[0]][3 + n - 2]}, gain {gain[eq[0], k]:.4%}"))
        on = np.array([min(p) for p in pts])[took]
        if took.any():
            mx = np.array([max(p) for p in pts])[took]
            summary.append((f"n = {n}: shapes where the greedy takes a gap disc have angles in",
                            (f"min angle {180 * on.min() / a.N:.1f}..{180 * on.max() / a.N:.1f} deg, "
                             f"max angle {180 * mx.min() / a.N:.1f}..{180 * mx.max() / a.N:.1f} deg")))
    with open(a.out / "greedy_vs_chains_summary.tsv", "w") as f:
        f.write("quantity\tvalue\n")
        f.writelines(f"{k}\t{v}\n" for k, v in summary)
    for k, v in summary:
        print(f"{k}: {v}")
    print(f"runtime: {time.time() - t0:.0f} s")     # printed only, so that the summary file is reproducible


if __name__ == "__main__":
    main()
