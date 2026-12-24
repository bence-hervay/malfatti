# The proof for up to sixteen discs, written out

This is the proof behind [`Ten.lean`](../../Ten.lean) and [`Sixteen.lean`](../../Sixteen.lean) in words. All of it is
proved in Lean as well; the names in `code` are the theorems in this folder, or in [`Modules/General/`](../General/).
The computer is needed only for the last step, a finite check for every core. The short version is in the
[README](README.md).

## 1. Regions and cores

Let $T$ be a triangle, scaled so that its incircle has radius 1. The *nodes* of a packing are the three sides and the
discs. Two nodes are joined if they touch, and the sides are joined with each other.

**Optimal packings are triangulations.** For every $n$ there is an optimal packing of $n$ discs (`exists_optimal`),
and all its radii are positive: finitely many discs do not fill a triangle, so instead of a disc of radius 0 there
would be room for a larger one. In an optimal packing every contact has a face on both sides, that is, three nodes
that touch each other (`exists_triangulation`). Glue the faces together along the contacts. This gives a connected
closed surface with $n+3$ nodes. There are at most $3n+3$ contacts, with those between the sides, so by Euler's
formula it is a sphere: the contact graph is a triangulation, and the three sides are one of its faces
(`exists_contactSurface`).

**Regions.** A *region* is the space between three nodes that touch each other. There are three kinds:

* the whole triangle;
* a *corner*: between two sides and a disc;
* a *gap*: between three nodes, at most one of them a side.

If $u$, $v$, $w$ touch each other but are not a face, then the discs in the region between them are exactly the nodes
inside of the triangle $uvw$ in the triangulation (`ContactSurface.within_iff`): a disc in the region cannot touch a
disc outside, because the two parts have only the contact points of $u$, $v$, $w$ in common.

**The gasket of a region.** Put in the disc that touches all three nodes, and go on in the three smaller regions. All
these discs are the *gasket* of the region $D$. Let $G_N(D)$ be the sum of $r^2$ over its $N$ largest discs.

**Stacked regions and cores.** A region is *stacked* if it is empty, or if a disc touches its three nodes and the
three smaller regions are stacked. Then its discs are gasket discs. A *core* is a triangulation with $k \ge 3$ inner
nodes in which every triangle is a face, except the outer one. (With 2 inner nodes there is none.)

If a region is not stacked, take a smallest one inside of it that is not stacked. No disc in it touches all three
nodes, because then the three smaller regions would be stacked, and so would be the region. So its largest separating
triangles cut it into a core, and all the faces of this core are stacked. The numbers $c_k$ of cores follow from the
numbers of all triangulations, $A(x) = 1 + x + 3x^2 + 13x^3 + \dots$ ([OEIS A000260](https://oeis.org/A000260)): each
one is empty, or begins with one disc or with a core, so

$$
A = 1 + x A^3 + \sum_{k \ge 3} c_k x^k A^{2k+1},
$$

which gives 1, 3, 12, 52, 241, 1173, … ([OEIS A000256](https://oeis.org/A000256)). Lean does not use this formula. It
proves that the search which lists the cores finds all of them (`complete_leaves`).

## 2. It is enough that every core loses

**Theorem 1** (`optimalInGasket_of_loses`, `greedyIsOptimal_of_gasket`). Suppose that for every core with $k$ discs,
every region $D$ and every number $N \ge k$, with $N \le n$ for the triangle, $N \le n-1$ for a corner and $N \le n-2$
for a gap:

> if the core lies in $D$ in an optimal packing, with $N-k$ more discs that are stacked in its faces, then these $N$
> discs have together $\sum r^2 \lt G_N(D)$.

Then the greedy packing of $n$ discs is optimal.

*Proof.* Let $P$ be an optimal packing of $m \le n$ discs. If the whole triangle is not stacked, some region $D$ of
$P$ is a core with stacked faces. Let $N$ be the number of discs in $D$. The discs around $D$ are not among them, so
$N \le m$, $N \le m-1$ or $N \le m-2$. Replace the $N$ discs by the $N$ largest gasket discs of $D$. This is a packing
of $m$ discs with a larger area, a contradiction. So all discs of $P$ are discs of the gasket of $T$. Greedy takes the
largest discs of this gasket, so it has at least the area of $P$. ∎

## 3. Overlapping discs

**Lemma 2** (`Packing.Optimal.area_le_of_overlap`). Let $P$ be an optimal packing with centres $p_v$ and radii $r_v$.
For some of its discs let other discs be given, with centres $q_v$ and radii $R_v$, such that

* two of the new discs overlap or touch, whenever the old ones touch;
* a new disc reaches every other node (a side, or a disc that stays) that the old one touches.

Then $\sum r_v^2 \le \sum R_v^2$.

*Proof.* Move the packing a little *away* from the new discs: for a small $\varepsilon \gt 0$ let

$$
p_v' = p_v + \varepsilon (p_v - q_v), \qquad r_v' = r_v + \varepsilon (r_v - R_v).
$$

Let $u$ and $v$ touch, and let $e$ be the unit vector from $p_u$ to $p_v$. Then the distance of the new centres is at
least

$$
\langle e, p_v' - p_u' \rangle = (1 + \varepsilon)(r_u + r_v) - \varepsilon \langle e, q_v - q_u \rangle \ge (1 + \varepsilon)(r_u + r_v) - \varepsilon (R_u + R_v) = r_u' + r_v'.
$$

The same holds for the sides and for the discs that stay. What does not touch in $P$ stays apart if $\varepsilon$ is
small. So this is a packing, and its area is not larger than that of $P$. To first order in $\varepsilon$ this says
$\sum r_v (r_v - R_v) \le 0$, so $\sum r_v^2 \le \sum r_v R_v$, and Cauchy–Schwarz gives the rest. ∎

So nobody has to know the radii of the packing. Any overlapping discs with the right contacts give a bound, and if
they are close to the real ones, the bound is good.

**The stacked discs in the faces** (`Surface.Describes.exists_discs`). The core does not say what is in its faces. So
we choose overlapping discs for the core, and for each face a finite tree of gaps with a disc for every gap that
reaches the three nodes around it. A stacked disc of $P$ sits in some gap. If this gap is in the tree, take its disc.
If not, take a copy of the last disc of the tree on the way to this gap. This satisfies the conditions of Lemma 2,
because two copies of the same disc overlap. So the $N-k$ stacked discs count at most as much as the $N-k$ largest
numbers $R^2$ in the trees, where the disc at the end of a branch may be used again and again, and every other disc
once.

## 4. All shapes at once

**The shapes.** Every region is similar to one in the following list, and each of them is given by two numbers. Node 0
is at the bottom, node 1 on the right, node 2 on the left. For a disc with centre $(x, y)$ and radius $r$ let

$$
S = x^2 + y^2 - r^2, \qquad z = y - r, \qquad u = y + r - 2.
$$

| region | shape | the disc reaches the nodes 0, 1, 2 if |
|---|---|---|
| triangle, incircle with centre $(0, 1)$ | $p \le q$: the tangents of half the two smaller angles, $0 \lt p$, $q^2 + 2pq \le 1$ | $z \le 0$, $\quad q^2 z - 2qx - u \le 0$, $\quad p^2 z + 2px - u \le 0$ |
| corner | $t = \tan((\pi - X)/4)$ for the angle $X$ of the corner, $0 \lt t \lt 1$ | $t^2 S/2 + z \le 0$, $\quad$ and the sides as above with $p = q = t$ |
| gap, the smallest disc is the unit disc with centre $(0, 1)$ | curvatures $0 \le k \le l \le 1$ of the other two nodes with $l \gt 0$, and $s = \sqrt{kl + k + l}$ instead of $l$ | $kS/2 + z \le 0$, $\quad$ it reaches the unit disc, $\quad (s^2 - k)S/2 + kz + 2sx - u \le 0$ |

**Cells.** The shapes are covered by triangles (segments for a corner), which are halved as often as needed. A shape
in a cell is a mean of its three corners, with weights $w_0 + w_1 + w_2 = 1$. Everything below comes from one identity
for means (`mix_mul`):

$$
\Big(\sum_k w_k a_k\Big)\Big(\sum_k w_k b_k\Big) = \sum_k w_k a_k b_k - \sum_{k \lt l} w_k w_l (a_k - a_l)(b_k - b_l).
$$

**Discs in a cell.** At each corner $k$ of the cell let overlapping discs $(q^k, R^k)$ with all the contacts be given.
For the shape with the weights $w$ take

$$
q = \sum_k w_k q^k, \qquad R = \sum_k w_k R^k + \sum_{k \lt l} w_k w_l e_{kl}.
$$

Two such discs overlap for every shape in the cell, even with $e_{kl} = 0$, because the distance is convex. The
conditions for the outer nodes are polynomials in the shape and the disc. They hold at the corners, and by the
identity they are missed in between by at most a sum of $w_k w_l$ times numbers that can be computed from the corners.
If the radius grows by $\delta$, the left side of each condition in the table falls by at least $\delta$. So large
enough numbers $e_{kl} \ge 0$ can be computed for each disc (`grow_sound`). With $E = \max e_{kl}$, and because
$\sum_{k \lt l} w_k w_l \le 1/3$,

$$
R^2 \le \sum_k w_k (R^k)^2 + \sum_{k \lt l} w_k w_l \Big( e_{kl} \big( 2 \max_j R^j + E/3 \big) - (R^k - R^l)^2 \Big).
$$

Adding this up over the discs gives numbers $A_k$ and $E_{kl}$ such that the discs of the region have
$\sum r^2 \le \sum_k w_k A_k + \sum_{k \lt l} w_k w_l E_{kl}$.

**Greedy in a cell.** Any $N$ different gasket discs of the region give a lower bound for $G_N(D)$. Their curvatures
are sums of $k$, $l$, $s$ and 1 (gap), or of powers of $1/t$ (corner, triangle, with $t$ for one of the angles), with
natural numbers as coefficients. These are convex functions of the shape, so a mean of numbers at the corners of the
cell is an upper bound for the curvature. And if a disc has curvature at most $c$, then $r^2 \ge y^2 (3 - 2yc)$ for
every $y \ge 0$, which is affine in $c$. For the discs of a chain in a triangle or a corner there are similar
tangents, directly for the powers of $t$. This gives numbers $g_k$ at the corners with $\sum_k w_k g_k \le G_N(D)$
(`tables_sound`). They do not depend on the core, so there is one table of cells for each kind of region.

**The test** (`wins_sound`). Let $s_k = g_k - A_k$. The core loses in the whole cell if all $s_k$ are positive and

$$
E_{kl} \le s_k + s_l \quad \text{for all } k \lt l, \qquad \text{or} \qquad \max E_{kl} \lt 3 \min s_k.
$$

In the first case this follows from $\sum_k w_k s_k = \sum_k w_k^2 s_k + \sum_{k \lt l} w_k w_l (s_k + s_l)$, in the
second one from $\sum_{k \lt l} w_k w_l \le 1/3$.

## 5. What the computer does

For every core with $k$ discs, for $k \le n$ in the triangle, $k \le n-1$ in a corner and $k \le n-2$ in a gap, and
for every cell of the table, it needs discs at the corners of the cell that pass the checks above. The discs are found
with floating point numbers, but this does not matter for the proof: whatever they are, they are rational numbers with
a power of 2 in the denominator, and the checks are exact computations with integers (`Check.checkCore_sound`). If a
cell fails, it is halved and tried again.

* **Up to 10 discs** the kernel does these checks (`Packed.checkCore_sound`, `allLose_of_states`). There all contacts
  are written as linear conditions for the vectors $(x, y, r, S, 1)$, so that one multiplication of large numbers
  tests many of them. How much the discs have to grow is not computed but part of the certificate, and it is checked
  in the same way.
* **Up to 16 discs** compiled code does them, with `native_decide`: 1,334,201,952 cores (`greedyIsOptimal_of_passes`).

Nothing in sections 1 to 4 depends on $n$. For larger $n$ only the number of cores grows, by a factor of five to six
for each disc.

## Credit

The idea to bound an optimal packing by overlapping discs is also in [Jackn0's](https://github.com/Jackn0/melissen)
Lean proof for up to 10 discs ("reverse packings"), and cutting along separating triangles into cores is in a
manuscript there. The proof here was written separately.