# Malfatti problem: proving the optimality of greedy for 4-16 disks

*Bence Hervay*

![The optimal packing of four discs as the triangle changes shape](media/packing.gif)

Place n discs in a triangle, without overlaps, so that their total area is as large as possible.
**For up to sixteen discs the greedy placement is optimal in every triangle**, and this repository proves
it in Lean: for up to ten discs with Lean's kernel alone, from eleven to sixteen with compiled code
(`native_decide`).

## Background

In 1803 Gian Francesco Malfatti asked how to cut three cylindrical columns out of a triangular prism
of marble so that their total volume is as large as possible. That is: three non-overlapping discs
in a triangle, with the largest total area. He conjectured that the answer is the three circles that
touch each other and two sides each, now called the
[Malfatti circles](https://en.wikipedia.org/wiki/Malfatti_circles). It is a pretty interesting
geometrical question in itself, for example how to construct these circles for a given triangle with
just a straightedge and a compass (a Euclidean construction; Steiner gave a simple one in 1826).

But it turns out that there is quite a simple counterexample: an isosceles triangle with a very sharp
apex. There the Malfatti circles have about 1 + 1/4 + 1/4 times the area of the incircle, while three
circles stacked towards the apex have about 1 + 1 + 1: approximately double (Eves, 1946). So the
conjecture cannot hold for all triangles, and the interesting thing is that it fails even for the
equilateral triangle, although only by a tiny margin: there the Malfatti circles have 1.35% less area
than the greedy ones (Lob and Richmond, 1930).

| ![The Malfatti circles and the greedy discs in a sharp isosceles triangle](figures/malfatti-sharp.png) | ![The Malfatti circles and the greedy discs in the equilateral triangle](figures/malfatti-equilateral.png) |
| :-: | :-: |
| apex 10°: Malfatti circles (left) 1.40 incircles, greedy (right) 2.20; as the apex gets sharper, 1.5 against 3 | equilateral: Malfatti circles (left) 1.206 incircles, greedy (right) 1.222 |

The better placement is the greedy one: the incircle (the inscribed circle) first, then the largest
circle in the 3 remaining regions, then the largest circle in the 5 remaining regions, and so on. In
1994 Zalgaller and Los' proved that for 3 circles this is in fact always optimal, in terms of
maximising the total area of the discs. Melissen (1997) conjectured that the greedy placement is
optimal for any number of circles.

![Greedy packings of one to four discs in a few triangles](figures/packings.png)

## Results

This question remained open for more than 3 circles. Now I have proved in Lean that for 4 circles the
greedy placement is in fact always optimal. The same framework also proves 1, 2 and 3 circles. And with
more general methods, where the computer goes through all the cases, it is now proved for up to 16 circles
([More discs](#more-discs)).

```lean
theorem greedyIsOptimal_ten {n : ℕ} (hn : n ≤ 10) : GreedyIsOptimal n
theorem greedyIsOptimal_sixteen {n : ℕ} (hn : n ≤ 16) : GreedyIsOptimal n      -- with native_decide
```

In words: place discs greedily in a triangle, each time a largest one that still fits. Then the first
n of them have at least as much area as any n discs in the triangle that do not overlap.

```lean
theorem euclideanMelissen_four : EuclideanMelissen 4
```

This gives the area as well: in a triangle ABC with inradius ρ, four closed discs with disjoint
interiors have total area at most πρ²(1 + s), where s is the sum of the three largest numbers among the
t<sup>4</sup>, t<sup>8</sup>, t<sup>12</sup> of the three angles (t is defined below). The best
corner-chain packing reaches this bound, so the bound is the optimum (`isGreatest_four`), and for up to
four discs the greedy placement has exactly this area (`greedy_area`).

| n | Lean theorem | known before |
|---|---|---|
| 1 | `melissen_one`, `euclideanMelissen_one` | the incircle |
| 2 | `melissen_two`, `euclideanMelissen_two` | Andreescu, Mushkarov and Stoyanov (2006); Andreatta, Bezdek and Boroński (2011) |
| 3 | `melissen_three`, `euclideanMelissen_three` | Zalgaller and Los' (1994) |
| 4 | `melissen_four`, `euclideanMelissen_four`, `isGreatest_four`, `volume_iUnion_le_four` | **new** |
| 5 to 10 | `greedyIsOptimal` (n ≤ 5), `greedyIsOptimal_six`, `greedyIsOptimal_ten` | [Jackn0](https://github.com/Jackn0/melissen) (n ≤ 10) and [Yuki Shimmen](https://github.com/shimmen3141/melissen-five-lean) (n = 5), both December 2026 |
| 11 to 16 | `greedyIsOptimal_sixteen`, with `native_decide` | n ≤ 13: a computer proof by [Jackn0](https://github.com/Jackn0/melissen), not in Lean and not reviewed yet; 14 to 16: **new** as far as I know |

Since I made the four-disc result public, other people have built on its ideas and Lean code to prove
that greedy is optimal for more circles (the links in the table). The methods for more discs in this
repository are separate ones, and they are the same for every n.

The theorems for up to ten discs are checked by Lean's kernel and depend only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, no `native_decide`, no new axiom. For
eleven to sixteen discs the kernel would be too slow, so there the checks are run by compiled code with
`native_decide` ([what this means](#compiled-code-for-more-than-ten-discs)).

## The parametrisation

![Notation: vertices A, B, C, sides a, b, c, angles α, β, γ](figures/notation.png)

A, B, C are the vertices, a, b, c the sides opposite them, and α, β, γ the angles at them. Scale the
triangle so that its incircle is the unit circle at the origin, and describe its shape by

$$
t_A = \tan\frac{\pi - \alpha}{4}, \quad t_B = \tan\frac{\pi - \beta}{4}, \quad t_C = \tan\frac{\pi - \gamma}{4}, \qquad 0 < t < 1.
$$

I wanted something that satisfies a few constraints: relatively simple, mathematically clean and
justified, and, importantly, the disc sizes should be rational or polynomial functions of the
parameters, so that comparing the total area of the discs in two arrangements is a polynomial check.
This one does all of that:

* **The shapes form a quadric.** The three quarters (π − α)/4, … add up to π/2, so
  $t_A t_B + t_B t_C + t_C t_A = 1$, and every such triple in (0, 1) is exactly one triangle shape.
* **Corner chains are powers.** The discs stacked into the corner at A, each touching both sides and
  the previous one, starting from the incircle, have radii $t_A^2, t_A^4, t_A^6, \dots$, so their
  areas are $t_A^4, t_A^8, \dots$.
* **The gap discs are rational too**, because of
  [Descartes' theorem](https://en.wikipedia.org/wiki/Descartes%27_theorem): for a circle touching a
  line and two touching circles that also touch the line, the square roots of the curvatures add
  up, as in [Ford circles](https://en.wikipedia.org/wiki/Ford_circle). Here every radius is a perfect
  square, so the square roots disappear: the gap disc between the incircle and the first corner disc
  has radius $t^2/(1+t)^2$. The same happens for the gap discs deeper in, as in an
  [Apollonian gasket](https://en.wikipedia.org/wiki/Apollonian_gasket) or a
  [Pappus chain](https://en.wikipedia.org/wiki/Pappus_chain).
* **Even the Malfatti radii are rational**: $r_A = (1 + t_A)/((1 + t_B)(1 + t_C))$, and the same for
  B and C.
* **The sides are rational.** Their normals point at angles 4 times (π − α)/4 and so on, whose cosines
  and sines are rational in t. Containment, touching and non-overlap are polynomial conditions.

| ![Corner chains](figures/chains.png) | ![Corner chains and gap discs](figures/chains-gap.png) |
| :-: | :-: |
| corner chains: radii 1, t², t⁴, … | with the gap discs t²/(1 + t)² |

The colours mark how deep a disc sits: the incircle blue, then violet, fuchsia and pink down a corner
chain; a gap disc is one level deeper than the deeper of its two neighbours.

For up to four discs the greedy placement only takes corner-chain discs, so its area is π(1 + the
sum of the n − 1 largest of the numbers t<sup>4j</sup>) for the three angles and j = 1, 2, 3: a polynomial in
each region of the shape space.

**The shape space** is the triangle of angle triples (α, β, γ), drawn as an equilateral triangle:
the centre is the equilateral triangle, and the corner marked α is where α approaches π.

| <img src="figures/shape-space.png" alt="Triangle shapes across the shape space" width="300"> | <img src="media/parametrisation.gif" alt="Moving around in the shape space" width="600"> |
| :-: | :-: |
| shapes across the shape space, each with the same incircle | moving around, with an incircle of the same size |

## Contact graphs

Each disc has 3 degrees of freedom: 2 for its position and 1 for its radius. In an optimal packing
nothing can move or grow, so the contacts (with sides or between discs) must pin down all 3n degrees
of freedom: there are at least 3n of them. Draw the contacts as a graph: the three sides are the outer
triangle, the n discs are the nodes inside, and the contacts are the edges. The graph is planar, so it
has at most 3(n + 3) − 6 edges, 3 of which are the triangle's own corners. That leaves at most 3n
contacts: exactly the number of degrees of freedom.

![A packing with its contacts, and its contact graph](figures/contact-graph-example.png)

So the contact graphs to consider are the triangulations of a triangle with n nodes inside. They are
counted by [OEIS A000260](https://oeis.org/A000260): 1, 3, 13, 68, 399, 2530 for n = 1, …, 6, and
up to relabelling the sides by [OEIS A002713](https://oeis.org/A002713): 1, 1, 4, 16, 78, 457. Here
they are for three and for four discs, each solved in the equilateral triangle (for four discs, also
[each in a shape where its smallest disc is largest](figures/contact-graphs-n4-shapes.png)):

![The 4 contact graphs of three discs](figures/contact-graphs-n3.png)

![The 16 contact graphs of four discs](figures/contact-graphs-n4.png)

## Which arrangement is optimal

It depends on the shape of the triangle. These are the regions of the shape space where each greedy
arrangement wins, for two, three and four discs:

| ![Regions for two discs](figures/regions-n2.png) | ![Regions for three discs](figures/regions-n3.png) | ![Regions for four discs](figures/regions-n4.png) |
| :-: | :-: | :-: |
| 2 discs: the incircle and a corner disc at the sharpest angle | 3 discs: 1+1 (purple, 39%), 2+0 (red, 61%) | 4 discs: 1+1+1 (purple, 8%), 2+1+0 (red, 48%), 3+0+0 (light, 44%) |

From five discs on, gap discs come in as well, in the middle part of the map: on 3.5% of the shapes for
five discs, and on 28% for six. The packings below the maps show which colour is which arrangement.

| <img src="figures/optima-n5.png" alt="Regions for five discs, with a packing for each colour" width="440"> | <img src="figures/optima-n6.png" alt="Regions for six discs, with a packing for each colour" width="440"> |
| :-: | :-: |
| 5 discs | 6 discs |

### Which boundaries are straight?

The boundaries all look straight, but only some of them are. On a boundary two discs compete for the
last place, so they have the same radius there. Every disc except the incircle sits between the
incircle and one corner, and its radius depends only on the angle at that corner. So what matters is
which two discs compete. For six discs:

| <img src="figures/boundaries.png" alt="The boundaries for six discs, coloured by kind" width="440"> | <img src="media/boundaries.gif" alt="The boundaries moving from the angles to the logarithms and back, with every bend drawn 5 times larger" width="440"> |
| :-: | :-: |
| the boundaries for 6 discs | from the angles to the logarithms and back, every bend drawn 5 times larger |

| colour | the two discs | their radii are equal when | straight? |
|---|---|---|---|
| white | the same disc at two corners | t<sub>A</sub> = t<sub>B</sub> | yes: α = β |
| cyan | a gap disc and a chain disc at the same corner | t<sub>A</sub> has a fixed value | yes: α is constant, parallel to a side of the map |
| orange | chain discs of different depth at two corners | t<sub>A</sub><sup>i</sup> = t<sub>B</sub><sup>j</sup> | almost |
| red | a gap disc and a chain disc at two corners | for example t<sub>A</sub>/(1 + t<sub>A</sub>) = t<sub>B</sub><sup>2</sup> | almost |

* **Almost** means that they bend by at most 0.6% of their length. For the orange ones the reason is
  that $-\log t_A = \alpha/2 + \alpha^3/48 + \dots$: with only the first term, $t_A^i = t_B^j$ would be
  the straight line iα = jβ through a corner of the map.
* **In logarithms** the orange ones are exactly straight: draw the shape by the ratios of
  log t<sub>A</sub>, log t<sub>B</sub>, log t<sub>C</sub> instead of the angles. But then the cyan
  ones bend, as in the animation.
* **For up to four discs** greedy takes only chain discs, so there are only white and orange boundaries:
  $t_B = t_A^2$ for three discs, $t_C = t_A^2$ and $t_B = t_A^3$ for four.
* **The golden ratio** appears too: the gap disc t²/(1 + t)² is as large as the second chain disc
  t<sup>4</sup> when t(1 + t) = 1, so t is 1 over the golden ratio and the angle is 53.13°, the one in
  the 3-4-5 triangle.

### How much of the triangle is covered

This is the fraction of the triangle that the optimal packing covers, for one to four discs (at most
0.605, 0.697, 0.762 and 0.806):

| ![Density, one disc](figures/density-n1.png) | ![Density, two discs](figures/density-n2.png) | ![Density, three discs](figures/density-n3.png) | ![Density, four discs](figures/density-n4.png) |
| :-: | :-: | :-: | :-: |
| 1 disc | 2 discs | 3 discs | 4 discs |

## The proof for four discs

1. **Reduction.** An optimal packing exists. If one of its discs has radius 0, the case of n − 1
   discs applies.
2. **Rigidity.** No disc of an optimal packing can move and grow on its own, and the packing cannot
   be flexed: moving it both ways along a flex keeps it a packing, so by optimality the radii cannot
   change, and then the disc furthest in the direction of motion would have nothing holding it. So
   the contact equations have only the zero solution, and there are at least 3n contacts. (Lean
   never needs planarity: counting and a few separation lemmas do its job.)
3. **The case tree.** The contacts of four discs are encoded as a small bit pattern. Lean's kernel
   checks all 21,120 patterns: the 1,487 that pass the counts each come with a certificate that names
   one of 20 leaf lemmas.
4. **The leaves.** 7 of them show that a pattern cannot occur (for example: of four discs touching
   each other, one touches no side; of three pairwise touching discs on a side, the middle one is
   enclosed by the other two and the side). The other 13 compare an arrangement with the greedy value
   by polynomial inequalities in t, checked with exact rational certificates; the hardest, three corner
   discs, two of them kept apart by a fourth disc on their common side, by a branch and bound over boxes
   of shapes and disc sizes.

Numerically, the closest competitor of the greedy placement for four discs is the incircle with two
corner discs and the gap disc beside one of them: 0.72% less area, at angles of about 46.73°, 46.73°
and 86.53°.

## More discs

The proof above goes through 20 cases one by one, which would not work for many more discs. So there are
also two methods where the computer does all of it. Both use the same fact: if every disc sits in a gap
between three nodes that touch each other, one disc after the other, then all discs belong to the
[Apollonian gasket](https://en.wikipedia.org/wiki/Apollonian_gasket) of the triangle, and greedy takes its
largest discs. So only the other contact graphs have to be excluded.

<img src="figures/sixteen.png" alt="The optimal packing of 16 discs in an irregular triangle, with its contacts" width="440">

The optimal packing of 16 discs in the triangle with the angles 57°, 73° and 50°, with all its contacts. There is one
colour for each depth: the incircle, the discs in its corners, the discs in the gaps next to those, and so on.

**Up to 6 discs: one certificate for each contact graph.** The computer writes a certificate that the
packing has less area than some n discs of the gasket. The shape space is cut into cells, in each cell the
certificate has bounds for all the radii, and Lean checks them. For 6 discs these are 1,102 certificates
with 79,528 cells ([details](lean/Modules/General/README.md)).

![The five contact graphs of four discs that need a certificate, and the cells of the certificates](figures/certificate-cells.png)

**Up to 16 discs: cores.** Where the construction with the gaps gets stuck, there is a smaller piece, a
*core*: at least three discs in the triangle, in a corner or in a gap, such that no disc sits between three
nodes that touch each other. It is enough that greedy beats every core. There are far fewer cores than contact graphs
([OEIS A000256](https://oeis.org/A000256): 1, 3, 12, 52, 241, 1173, … with 3, 4, 5, … discs). And the radii do not have to be
computed exactly: discs that *overlap* wherever the discs of an optimal packing touch have at least as much
area, so a few overlapping discs with rational coordinates are a proof for a whole cell of shapes
([details](lean/Modules/Cores/README.md), and [the whole proof written out](lean/Modules/Cores/PROOF.md)).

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

![vCPU hours for each number of discs, on a logarithmic scale](figures/proof-cost.png)

The cores in the triangle, in a corner and in a gap are counted together, and each row also covers all smaller n. The
hours marked with ≈ (the open dots) are estimated from the times per core in the runs for 10 and 16 discs. The 347
hours were about 3.5 hours on two rented machines with 56 vCPUs each, for $2.30.

One more disc takes 5 to 6 times as long, and compiled code is about 100 times faster than the kernel. With
the kernel, 11 discs would still be possible (about 9 hours, and 7 GB of proofs instead of 1.3), but 16
discs would take tens of thousands of hours.

That this is enough is proved for every n, so for one more disc only the computation is missing. For all n at once
the question is still open.

## What you need to trust

Lean checks every proof. What a reader has to check is that the theorems say what they should. The
statement about greedy placements uses only Mathlib notions and two short definitions from
[`lean/Definitions/EuclideanGreedy.lean`](lean/Definitions/EuclideanGreedy.lean):

```lean
structure IsGreedy (S : Set Plane) (c : ℕ → Plane) (r : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ r k
  subset : ∀ k, closedBall (c k) (r k) ⊆ S
  disjoint : ∀ k, ∀ j < k, Disjoint (ball (c k) (r k)) (ball (c j) (r j))
  largest : ∀ k (p : Plane) (s : ℝ), 0 ≤ s → closedBall p s ⊆ S →
    (∀ j < k, Disjoint (ball p s) (ball (c j) (r j))) → s ≤ r k

def GreedyIsOptimal (n : ℕ) : Prop :=
  ∀ A B C : Plane, AffineIndependent ℝ ![A, B, C] →
    ∀ (c : ℕ → Plane) (r : ℕ → ℝ), IsGreedy (convexHull ℝ {A, B, C}) c r →
    ∀ (c' : Fin n → Plane) (r' : Fin n → ℝ), (∀ i, 0 ≤ r' i) →
      (∀ i, closedBall (c' i) (r' i) ⊆ convexHull ℝ {A, B, C}) →
      (Pairwise fun i j => Disjoint (ball (c' i) (r' i)) (ball (c' j) (r' j))) →
      ∑ i, π * r' i ^ 2 ≤ ∑ k ∈ Finset.range n, π * r k ^ 2
```

`Plane` is `EuclideanSpace ℝ (Fin 2)`. Discs can always be placed greedily (`exists_isGreedy_triangle`).
The statement with the area for up to four discs uses four short definitions from
[`lean/Definitions/Euclidean.lean`](lean/Definitions/Euclidean.lean):

```lean
noncomputable def tanQuarter (X : ℝ) : ℝ := Real.tan ((π - X) / 4)

noncomputable def chainValue (t : Fin 3 → ℝ) (m : Fin 3 → ℕ) : ℝ :=
  1 + ∑ X, ∑ j ∈ Finset.Icc 1 (m X), t X ^ (4 * j)

noncomputable def greedyValue (t : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ⨆ m : {m : Fin 3 → ℕ // ∑ X, m X + 1 = n}, chainValue t m

def EuclideanMelissen (n : ℕ) : Prop :=
  ∀ (A B C : Plane) (hABC : AffineIndependent ℝ ![A, B, C]) (c : Fin n → Plane) (r : Fin n → ℝ),
    (∀ i, 0 ≤ r i) →
    (∀ i, Metric.closedBall (c i) (r i) ⊆ convexHull ℝ {A, B, C}) →
    (Pairwise fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) →
    ∑ i, π * r i ^ 2 ≤
      π * (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Plane).inradius ^ 2 *
        greedyValue ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] n
```

`chainValue t m` is the area, in units of πρ², of the incircle
and the first `m X` discs of the chain in each corner X, and `greedyValue t n` the largest of these
with n − 1 chain discs in all.

The proofs work with an equivalent normal form (incircle at the origin, the t's as coordinates,
[`lean/Definitions/`](lean/Definitions/)), and `euclideanMelissen_iff` proves the two forms
equivalent. [`lean/README.md`](lean/README.md) has the details, the layout of the proof, and how to
audit it.

### Compiled code for more than ten discs

`native_decide` compiles the check, runs it, and adds an axiom that says that the result was `true`. So for eleven to sixteen
discs one also has to trust Lean's compiler, and not only its kernel. `greedyIsOptimal_sixteen` depends on
968 such axioms: one for each of the 961 units that the computation was cut into, and 7 which say that no unit is
missing. That the check itself is right is proved in Lean like everything else.

## Repository structure

| path | contents |
|---|---|
| [`lean/`](lean/) | the Lean proof: `Definitions/` (what to trust), `Modules/` (the proof), `Results/`, `Six.lean`, `Ten.lean`, `Sixteen.lean` (the theorems), and the generators of its certificates |
| [`src/malfatti/`](src/malfatti/) | Python: the parametrisation, chain, gap and Malfatti discs, the greedy algorithm, contact graphs and solving them |
| [`scripts/`](scripts/) | the figures, the maps, the animations and the sweeps |
| [`tests/`](tests/) | tests of the Python package |
| [`figures/`](figures/), [`media/`](media/) | the pictures and animations |
| [`data/`](data/) | the numbers behind the figures, the outputs of the sweeps, and the contact types |

## On AI usage

The starting point was my numerical toolkit: the parametrisation, the contact graphs and the sweeps
that showed where each arrangement is optimal. The Lean proof (about 45,000 lines in 218 files, and the
generated certificates for more discs) and the Python in this repository were written by AI.

## Reproducing

### Requirements

* Linux on x86-64.
* [elan](https://github.com/leanprover/elan), Lean's installer: it installs the toolchain in
  `lean/lean-toolchain` (Lean 4.34.1) when it is first needed. Mathlib is pinned to `v4.34.1`
  (commit `d13f23b7`) in `lean/lake-manifest.json`.
* [uv](https://docs.astral.sh/uv/) for Python (3.11, in `.python-version`; the packages are locked in
  `uv.lock`: numpy 2.4.6, scipy 1.17.1, matplotlib 3.11.2, pillow 13.0.0).
* ffmpeg with libx264 and libvpx-vp9, only for the animations (6.1.1 was used).
* About 10 GB of disk for Mathlib and the build (2 GB more for ten discs), and 4 GB of memory for the largest Lean process.

### The Lean proof

```
git clone https://github.com/bence-hervay/malfatti
cd malfatti/lean
lake exe cache get                      # Mathlib's compiled files
lake build                              # prints the axioms of the main theorems at the end
lake build Six                          # six discs with the first method, about 30 minutes more
python3 scripts/check.py --leanchecker  # screen the sources, audit the constants, replay every module
```

This does not include ten and sixteen discs, see [the end of this page](#ten-and-sixteen-discs).

On a virtual machine with 2 vCPUs and 7.7 GiB of memory, the build takes about 45 minutes without
six discs, and replaying everything about an hour (with `--six --jobs 2`).
[`lean/README.md`](lean/README.md) has the details, and how to regenerate the certificate files from
their generators in `lean/generators/`.

### The figures, animations and sweeps

```
uv sync
uv run pytest                                      # 66 tests, a minute or two
uv run python scripts/figures.py all               # figures/ and their numbers in data/, about 30 s
uv run python scripts/animations.py all            # media/, about 6 minutes
uv run python scripts/boundaries.py                # the boundaries by kind, about 1 minute
uv run python scripts/optima_maps.py figures       # the maps for 3 to 6 discs, a few minutes each
uv run python scripts/history.py                   # the Malfatti numbers above, data/history*.tsv
uv run python scripts/contact_classes.py           # data/contact_classes.tsv
uv run python scripts/sweep_greedy.py              # greedy algorithm = best chain packing, n <= 4
uv run python scripts/sweep_contact_graphs.py      # every contact graph on a grid of shapes, n <= 4
uv run python scripts/sweep_optima.py              # the same against greedy, n = 3 to 6 (long, can be resumed)
```

`sweep_greedy.py` (half a minute) runs the literal greedy algorithm on 115,931 shapes and finds it equal
to the best chain packing for n ≤ 4 (to 1e-15). `sweep_contact_graphs.py` (four to six minutes) solves
every contact graph of n ≤ 4 discs on 1,711 shapes, and `sweep_optima.py` those of three to five discs
on 1,711 shapes and of six discs on 741: the best one is always the greedy one.

### Ten and sixteen discs

These proofs take long to build, so the compiled files are in the
[release](https://github.com/bence-hervay/malfatti/releases/tag/discs-16). A script fetches and unpacks them, compiles the
last part here, and prints the axioms of the theorem:

```
cd malfatti/lean
lake exe cache get
python3 scripts/fetch.py 10             # up to 10 discs, kernel only: 459 MB to download, 1.4 GB unpacked
python3 scripts/fetch.py 16             # up to 16 discs, native_decide: 0.4 MB
```

The download saves time, but one can also check it, all of it or a few random parts:

```
python3 scripts/fetch.py 10 --replay all    # every proof through the kernel again (leanchecker), about 2 CPU hours
python3 scripts/fetch.py 10 --replay 5      # 5 random units of 99
python3 scripts/fetch.py 16 --rerun 5       # run 5 random units of 961 again from the sources, about 20 minutes each
```

For 16 discs the files only record that the compiled checks said `true`, so there the way to check them is to run them
again. Or build everything without the download (this can be stopped, and goes on where it was):

```
lake build Ten                          # about 2 CPU hours
lake build Sixteen                      # about 350 CPU hours
```

The files only work with this version of Lean, and with the commit of the release or a later one with the same checker (the script
compares it).

## Licence

Copyright 2026 Bence Hervay. Licensed under the [Apache License 2.0](LICENSE).
