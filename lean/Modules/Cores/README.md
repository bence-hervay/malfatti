# Up to sixteen discs: cores

The first general method ([`Modules/General/`](../General/README.md)) needs a certificate for almost every contact graph, and
their number grows by a factor of about six with every disc. Here most of the contact graphs are not needed at all, and
what is left is cheaper to check.

```lean
theorem Statement.greedyIsOptimal_ten {n : ℕ} (hn : n ≤ 10) : GreedyIsOptimal n          -- Ten.lean, Lean's kernel alone
theorem Statement.greedyIsOptimal_sixteen {n : ℕ} (hn : n ≤ 16) : GreedyIsOptimal n      -- Sixteen.lean, with native_decide
```

## The steps

This is the short version, [PROOF.md](PROOF.md) has the whole proof written out.

1. **Cores.** The contacts of an optimal packing form a triangulation. If a disc touches three nodes (sides or discs) that touch
   each other, it cuts the region between them into three smaller ones. If this goes on until nothing is left, all discs are in the
   Apollonian gasket, and greedy takes its largest discs. Otherwise there is a smallest region where it gets stuck. It starts with a
   *core*: a triangulation with at least three discs where every triangle is a face. If every core loses against greedy in its
   region, greedy is optimal (`optimalInGasket_of_loses`). The region is the whole triangle, a corner with a disc, or a gap between
   three nodes. For k = 3, 4, … discs there are 1, 3, 12, 52, 241, 1173, … cores ([OEIS A000256](https://oeis.org/A000256)).
2. **Overlapping discs.** No radii have to be computed exactly. Take other discs that overlap or touch wherever the discs of an
   optimal packing touch. Then they have at least the area of the packing (`Packing.Optimal.area_le_of_overlap`). To see this,
   move the packing a little away from them. If they had less area, this would be a better packing.
3. **Cells.** The shapes of a region are cut into triangular cells. Three sets of overlapping discs at the corners of a cell give
   overlapping discs for every shape in between, if the radii grow by a small amount. So a few discs with rational coordinates
   settle a whole cell, and the check needs only sums and products of integers: no angles, no logarithms.
4. **Greedy.** In each cell there are lower bounds for the area of greedy, as affine functions. There is one table of them for each
   region, and all cores use it.

## The numbers

| n | cores | checked by | vCPU hours |
|---|---|---|---|
| 5 | 21 | kernel | ≈ 0.001 |
| 6 | 88 | kernel | ≈ 0.004 |
| 7 | 393 | kernel | ≈ 0.02 |
| 8 | 1,859 | kernel | ≈ 0.08 |
| 9 | 9,202 | kernel | ≈ 0.4 |
| 10 | 47,184 | kernel | 1.75 |
| 11 | 248,789 | `native_decide` | ≈ 0.07 |
| 12 | 1,341,845 | `native_decide` | 0.26 |
| 13 | 7,374,317 | `native_decide` | ≈ 2 |
| 14 | 41,172,821 | `native_decide` | ≈ 11 |
| 15 | 233,009,706 | `native_decide` | ≈ 60 |
| 16 | 1,334,201,952 | `native_decide` | 347 |

The cores in the triangle, in a corner and in a gap are counted together, and each row also covers all smaller n. The hours without ≈ are measured on
`c2d` machines of Google Cloud with all CPUs busy. The others are estimated from the times per core in the runs for 10 and 16
discs. The kernel also has to compute the tables for greedy once, another 0.3 hours for ten discs.

## Two checkers

* [`Checker/`](../../Checker/Check.lean) is for compiled code. The discs of a core are lists of numbers. `native_decide` runs the search
  for the cores, finds the discs in floating point, and checks them with integers.
* [`Packed/`](../../Packed/Check.lean) does the same check in a form that Lean's kernel can evaluate quickly. All discs of a core are in one
  number, with 128 bits for each of them, so that a few multiplications test all contacts at once. The certificates are found by
  compiled code, and the kernel only checks them: one theorem for each core, and several for the few large ones.

For both of them it is proved that the core loses if the check says `true` (`Check.checkCore_sound`, `Packed.checkCore_sound`),
and that no core is missing in the list (`complete_leaves`).

With the kernel, one more disc takes five to six times as long and as much space. The compiled proofs for ten discs have 1.3 GB. For
eleven it would be about 9 hours and 7 GB, for twelve 50 hours and 40 GB, and for sixteen tens of thousands of hours. This is why the
theorem for sixteen discs uses `native_decide`: one has to trust Lean's compiler there, and not only the kernel.

## Where things are

| path | contents |
|---|---|
| `Modules/Cores/` | the proof that the method is right, for every n; [`Defs.lean`](Defs.lean) has the statements that the parts share |
| `Checker/`, `Packed/` | what is evaluated (no Mathlib) |
| `N10/`, `N16/` | the generated units: 99 for ten discs, 961 for sixteen |
| `Ten.lean`, `Sixteen.lean` | the two theorems |
| `generators/cores/kernel.py 10`, `native.py 16` | write `N10/` and `N16/` |

```
lake build Ten                    # about two CPU hours
lake build Sixteen                # about 350 CPU hours; can be stopped and goes on where it was
python3 scripts/fetch.py 10       # or fetch the compiled units, see the main README
python3 scripts/fetch.py 16
```

Both ideas were used before by [Jackn0](https://github.com/Jackn0/melissen): overlapping discs in the Lean proof for up to 10 discs,
cores in a manuscript with computations for up to 13. The proof and the code here are separate.
