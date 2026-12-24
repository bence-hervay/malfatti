# More discs: a general method

For four discs, the first proof in this repository goes through 20 cases one by one. Here nothing is done case by case:
for each number of discs n the computer lists all contact graphs, writes a certificate for each of them, and Lean checks
the list and the certificates. The theorem that this is enough is proved once, for every n. For more than six discs there is a
faster method, [`Modules/Cores/`](../Cores/README.md).

```lean
theorem Statement.greedyIsOptimal {n : ℕ} (hn : n ≤ 5) : GreedyIsOptimal n
theorem Statement.greedyIsOptimal_six {n : ℕ} (hn : n ≤ 6) : GreedyIsOptimal n      -- lake build Six
```

In words: place discs greedily in a triangle, each time a largest one that still fits. Then the first n have at least as
much area as any n discs in the triangle that do not overlap
([`Definitions/EuclideanGreedy.lean`](../../Definitions/EuclideanGreedy.lean)).

## The steps

1. **Contact graphs are triangulations.** Take the three sides and the n discs as nodes and the contacts as edges. For an
   optimal packing this is a triangulation of a triangle with n nodes inside. They are counted by
   [OEIS A000260](https://oeis.org/A000260): 1, 3, 13, 68, 399, 2530. Lean's kernel lists them, for more discs in
   several pieces, so that it does not need too much memory. Up to relabelling the sides there are 1, 1, 4, 16, 78, 457
   ([OEIS A002713](https://oeis.org/A002713)).
2. **Stacked graphs.** In some of them every disc sits in a gap between three nodes that touch each other, one disc after
   the other ([OEIS A001764](https://oeis.org/A001764): 1, 3, 12, 55, 273, 1428). Then all the discs belong to the
   [Apollonian gasket](https://en.wikipedia.org/wiki/Apollonian_gasket) of the triangle, and the greedy discs are its
   largest ones. Nothing has to be computed.
3. **All other graphs lose.** For each of them a certificate shows that n discs of the gasket have more area.

| n | triangulations | stacked | need a certificate | cells | size | write | check |
|---|---|---|---|---|---|---|---|
| 2 | 3 | 3 | 0 | | | | |
| 3 | 13 | 12 | 1 | 40 | 13 kB | 1 s | 1 s |
| 4 | 68 | 55 | 13 | 644 | 0.2 MB | 20 s | 10 s |
| 5 | 399 | 273 | 126 | 7,878 | 2.9 MB | 5 min | 3 min |
| 6 | 2530 | 1428 | 1102 | 79,528 | 33 MB | 1.5 h | 30 min |

The times are for writing the certificates in Python and checking them in Lean, on two cores.

## One certificate

![The five contact graphs of four discs that need a certificate, and the cells of the certificates](../../../figures/certificate-cells.png)

The graph alone determines the radii: the angles between the contacts of a disc add up to 2π. With
labels $\ell = \frac{1}{2} \log r$ for the discs, and one more label for each gap between three discs, half of
this is

$$
\sum_y \arctan e^{c (\ell_y - \ell_x)} + (\text{corner angles}) = \pi, \qquad c = 1 \text{ or } 2.
$$

A larger neighbour means a larger angle, a larger disc smaller angles. So there is a maximum principle: labels whose
angles add up to less than π at every disc are upper bounds for the true ones.

The shapes of the triangle are cut into cells (by symmetry one sixth of the shape space is enough; the picture shows all
of it, the brighter the larger the loss). In a cell the certificate has labels at the three vertices, linear in between:

* upper bounds for all radii, and their area (a very small disc can get a much larger bound, its area does not matter),
* where the incircle is not one of the discs: lower bounds that would make a side of the triangle too long,
* the names of n gasket discs with more area.

The checker works with natural numbers and two tables, for $\arctan e^x$ and $e^x$, which Lean verifies too.

## One more disc

```
python generators/general/gen_certs.py 6      # writes Modules/General/Certs/N6
```

and a theorem like the one in [`Six.lean`](../../Six.lean), which puts the certificates together. Six discs are not part of
the default build: `lake build Six`.

With each disc there are about 9 times as many graphs that need a certificate, with 50 to 70 cells each on average. Seven discs
would have 9,213 graphs, so about 10 times as much of everything.
