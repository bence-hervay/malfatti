"""The contact types: rigid contact graphs (3n contacts, the triangulations of a triangle with n
discs inside) up to relabelling the sides, for n = 1..4, with their labels and descriptions.

Counts with the sides labelled: 1, 1, 3, 13, 68, 399, 2530 for n = 0..6 (OEIS A000260);
up to relabelling the sides: 1, 1, 1, 4, 16, 78, 457.

The labels (1.01, 2.01; 3.01-3.06; 4.001-4.043) come from the classification of contact patterns made
while the Lean proof was developed, which also lists the patterns with fewer than 3n contacts (not
rigid, so never optimal); the labels missing here belong to those. The Lean files name the types by these labels
(e.g. the leaf `Leaf.MalfattiChain4040` is about type 4.040). See malfatti.graphs.CONTACT_TYPES.

Output
    data/contact_classes.tsv, one row per contact type, in label order:
        type         the label
        n            number of discs
        labellings   number of different contact graphs with the sides named A, B, C (6 / symmetries)
        incircle     whether a disc touches all three sides
        greedy       the chain allocation if this is the type of a greedy packing (e.g. 2+1+0), else empty
        contacts     a representative contact pattern: "0:AB 1:ABC 2:A / 01,02,12" = disc 0 touches sides
                     A and B, disc 1 all three, disc 2 side A ("-": none); discs 0-1, 0-2, 1-2 touch
        panel        position of its picture in figures/contact-graphs-n{n}.png (and for n = 4 in
                     contact-graphs-n4-shapes.png), row by row from the top left
        description  which discs touch which sides and discs (I = incircle; corner disc = touches the
                     two sides at a corner; gap disc = touches a side and two touching discs on it)
Usage
    uv run python scripts/contact_classes.py [--nmax 6] [--out data/]
    (--nmax only changes the printed counts; the table stops at n = 4, where the labels stop)
"""

import argparse
from pathlib import Path

from malfatti.graphs import contact_classes, triangulations

DATA = Path(__file__).resolve().parents[1] / "data"
HEADER = ("type", "n", "labellings", "incircle", "greedy", "contacts", "panel", "description")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--nmax", type=int, default=6, help="largest n for the printed counts")
    ap.add_argument("--out", type=Path, default=DATA, help="output directory (default: data/)")
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    print("n  labelled  classes")
    for n in range(a.nmax + 1):
        print(f"{n}  {len(triangulations(n)):8d}  {len(contact_classes(n)):7d}")
    rows = [HEADER]
    for n in range(1, 5):
        for c in contact_classes(n):
            alloc = c.chain_allocation
            rows.append((c.label, n, len(c.images), "yes" if c.has_incircle else "no",
                         "" if alloc is None else "+".join(map(str, alloc)), c.pattern, c.index, c.description))
    with open(a.out / "contact_classes.tsv", "w") as f:
        f.writelines("\t".join(map(str, r)) + "\n" for r in rows)
    print()
    for r in rows[1:]:
        print(f"  {r[0]:6s} x{r[2]}  {r[5]:40s} {r[7]}")
    print(f"\nwrote {a.out / 'contact_classes.tsv'}")


if __name__ == "__main__":
    main()
