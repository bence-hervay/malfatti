"""Two classical numbers about the Malfatti circles, from the closed forms (units of the incircle area).

1. Equilateral triangle (Lob and Richmond 1930). With t = 1/sqrt(3) at every corner:
     Malfatti radius (1 + t)/(1 + t)^2 = 1/(1 + t) = (3 - sqrt 3)/2, area M = 3 r^2 = 9 - 9 sqrt(3)/2;
     greedy n = 3 = incircle + chain discs in two corners (radius t^2 = 1/3), area G = 1 + 2/9 = 11/9;
     G/M = (44 + 22 sqrt 3)/81.
2. Isosceles triangle with apex angle -> 0 (Eves 1946). t_apex -> 1, t_base -> tan(pi/8) = sqrt 2 - 1:
     Malfatti radii (1 + t_a)/(1 + t_b)^2 -> 1 at the apex and 1/(1 + t_a) -> 1/2 at the base,
     area -> 1 + 1/4 + 1/4 = 3/2;
     greedy n = 3 = incircle + two chain discs in the apex corner, radii t_a^2, t_a^4 -> 1,
     area -> 1 + 1 + 1 = 3. So the ratio tends to 2 ("nearly twice").

Output (also printed)
    data/history.tsv             quantity, value, closed form (where there is one)
    data/history_isosceles.tsv   apex angle, Malfatti radii and area, greedy radii and area, ratio,
                                 greedy type (chain discs per corner, sorted: 2+0+0 = both at the apex)
Usage
    uv run python scripts/history.py [--out data/]
"""

import argparse
import math
from pathlib import Path

from malfatti.maps import type_name
from malfatti.packings import best_allocation, chain_area, greedy, malfatti_packing, malfatti_radii
from malfatti.shape import Triangle

DATA = Path(__file__).resolve().parents[1] / "data"
APEXES = (60, 45, 30, 20, 10, 5, 1, 0.1, 0.01, 0.001)       # degrees


def equilateral(rows):
    T = Triangle.equilateral()
    M = malfatti_packing(T).area
    G = greedy(T, 3)
    s3 = math.sqrt(3)
    r = malfatti_radii(T.t)[0]
    print("1. Equilateral triangle, n = 3 (areas in units of the incircle area)")
    print(f"   Malfatti circles: radius {r:.12f} = (3 - sqrt 3)/2 = {(3 - s3) / 2:.12f}, "
          f"area {M:.12f} = 9 - 9 sqrt(3)/2 = {9 - 4.5 * s3:.12f}")
    print(f"   greedy: radii {', '.join(f'{d.radius:.12f}' for d in G.discs)} "
          f"(incircle + chain discs in two corners, type {type_name(best_allocation(T.t, 3))}), "
          f"area {G.area:.12f} = 11/9")
    print(f"   greedy/Malfatti = {G.area / M:.12f} = (44 + 22 sqrt 3)/81 = {(44 + 22 * s3) / 81:.12f}")
    print(f"   greedy exceeds Malfatti by {G.area / M - 1:.4%}; Malfatti falls short of greedy by "
          f"{1 - M / G.area:.4%}")
    print("   (the three corners tie; any two of them give the greedy packing)")
    rows += [("equilateral: Malfatti radius", f"{r:.12f}", "(3 - sqrt 3)/2"),
             ("equilateral: Malfatti area", f"{M:.12f}", "9 - 9 sqrt(3)/2"),
             ("equilateral: greedy area (n = 3)", f"{G.area:.12f}", "11/9"),
             ("equilateral: greedy/Malfatti", f"{G.area / M:.12f}", "(44 + 22 sqrt 3)/81"),
             ("equilateral: greedy/Malfatti - 1", f"{G.area / M - 1:.6%}", ""),
             ("equilateral: 1 - Malfatti/greedy", f"{1 - M / G.area:.6%}", "")]


def isosceles(rows, table):
    print("\n2. Isosceles triangle, apex angle -> 0, n = 3 (radii relative to the incircle)")
    print(f"   {'apex':>10} {'Malfatti radii (apex, base, base)':>36} {'Malfatti':>9} "
          f"{'greedy radii':>30} {'greedy':>9} {'ratio':>9}  greedy type")
    for apex in APEXES:
        T = Triangle.isosceles(math.radians(apex))
        r = malfatti_radii(T.t)
        M = float((r ** 2).sum())
        G = greedy(T, 3)
        kind = type_name(best_allocation(T.t, 3))
        print(f"   {apex:>8g}deg  ({r[0]:.6f}, {r[1]:.6f}, {r[2]:.6f})      {M:9.6f} "
              f"({', '.join(f'{d.radius:.6f}' for d in G.discs)})  {G.area:9.6f} {G.area / M:9.6f}  {kind}")
        table.append((f"{apex:g}", *(f"{x:.9f}" for x in r), f"{M:.9f}", *(f"{d.radius:.9f}" for d in G.discs),
                      f"{G.area:.9f}", f"{G.area / M:.9f}", kind))
    print("   limit: Malfatti radii (1, 1/2, 1/2), area 1 + 1/4 + 1/4 = 3/2; greedy radii (1, 1, 1), "
          "area 1 + 1 + 1 = 3; ratio 2")
    # where the greedy switches from one chain disc in each of two corners to two in the apex corner
    lo, hi = 1e-9, math.pi / 3                         # 2+0+0 at lo, not at hi
    for _ in range(100):
        mid = (lo + hi) / 2
        T = Triangle.isosceles(mid)
        lo, hi = (mid, hi) if T.t[0] ** 2 > T.t[1] else (lo, mid)
    print(f"   the greedy (= optimum) puts both discs in the apex corner iff t_apex^2 > t_base, "
          f"i.e. apex < {math.degrees(lo):.6f} deg; from there up to 60 deg it is incircle + one disc at the "
          f"apex + one in a base corner")
    T = Triangle.isosceles(lo)
    print(f"   check at the switch: chain area {chain_area(T.t, 3):.12f}")
    rows += [("isosceles: apex angle below which the greedy puts both discs at the apex (deg)",
              f"{math.degrees(lo):.6f}", "t_apex^2 = t_base"),
             ("isosceles, apex -> 0: greedy/Malfatti", "2", "3 / (3/2)")]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=Path, default=DATA, help="output directory (default: data/)")
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    rows, table = [], []
    equilateral(rows)
    isosceles(rows, table)
    with open(a.out / "history.tsv", "w") as f:
        f.writelines("\t".join(r) + "\n" for r in [("quantity", "value", "closed_form"), *rows])
    head = ("apex_deg", "malfatti_r_apex", "malfatti_r_base1", "malfatti_r_base2", "malfatti_area",
            "greedy_r1", "greedy_r2", "greedy_r3", "greedy_area", "ratio", "greedy_type")
    with open(a.out / "history_isosceles.tsv", "w") as f:
        f.writelines("\t".join(r) + "\n" for r in [head, *table])
    print(f"\nwrote {a.out / 'history.tsv'}, {a.out / 'history_isosceles.tsv'}")


if __name__ == "__main__":
    main()
