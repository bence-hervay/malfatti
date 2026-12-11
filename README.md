# The Malfatti problem for four discs, solved in Lean

*Bence Hervay*

![The optimal packing of four discs as the triangle changes shape](media/packing.gif)

Place n discs in a triangle, without overlaps, so that their total area is as large as possible.
**For four discs the greedy placement is optimal in every triangle**, and this repository proves it
in Lean (up to one short step on paper, see [What you need to trust](#what-you-need-to-trust)).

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
greedy placement is in fact always optimal. The same framework also proves 1, 2 and 3 circles.

```lean
theorem euclideanMelissen_four : EuclideanMelissen 4
```

In words: in a triangle ABC with inradius ρ, four closed discs with disjoint interiors have total
area at most πρ²(1 + s), where s is the sum of the three largest numbers among the
t<sup>4</sup>, t<sup>8</sup>, t<sup>12</sup> of the three angles (t is defined below). The best
corner-chain packing reaches this bound, so the bound is the optimum (`isGreatest_four`), and for up to
four discs that packing is the greedy one.

| n | Lean theorem | known before |
|---|---|---|
| 1 | `melissen_one`, `euclideanMelissen_one` | the incircle |
| 2 | `melissen_two`, `euclideanMelissen_two` | Andreescu, Mushkarov and Stoyanov (2006); Andreatta, Bezdek and Boroński (2011) |
| 3 | `melissen_three`, `euclideanMelissen_three` | Zalgaller and Los' (1994) |
| 4 | `melissen_four`, `euclideanMelissen_four`, `isGreatest_four`, `volume_iUnion_le_four` | **new** |

Every theorem is checked by Lean's kernel and depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, no `native_decide`, no new axiom.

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
of freedom: there are at least 3n of them. Draw the contacts as a graph: the three sides are the outer triangle,
the n discs are the nodes inside, and the contacts are the edges. The graph is planar, so it has at
most 3(n + 3) − 6 edges, 3 of which are the triangle's own corners. That leaves at most 3n contacts:
exactly the number of degrees of freedom.

![A packing with its contacts, and its contact graph](figures/contact-graph-example.png)

So the contact graphs to consider are the triangulations of a triangle with n nodes inside. They are
counted by [OEIS A000260](https://oeis.org/A000260): 1, 3, 13, 68, 399, 2530 for n = 1, …, 6, and
1, 1, 4, 16, 78 for n = 1, …, 5 up to relabelling the sides. Here they are for three and for four
discs, each solved in the equilateral triangle (for four discs, also
[each in a shape where its smallest disc is largest](figures/contact-graphs-n4-shapes.png)):

![The 4 contact graphs of three discs](figures/contact-graphs-n3.png)

![The 16 contact graphs of four discs](figures/contact-graphs-n4.png)

Which one is optimal depends on the shape. These are the regions of the shape space where each
greedy arrangement wins, for two, three and four discs. For four discs the boundaries look straight:
they are the curves $t_C = t_A^2$ and $t_B = t_A^3$ (and their relabellings), which bend by less than
0.6% of their length here; in logarithms they are linear: $\log t_C = 2 \log t_A$ and
$\log t_B = 3 \log t_A$.

| ![Regions for two discs](figures/regions-n2.png) | ![Regions for three discs](figures/regions-n3.png) | ![Regions for four discs](figures/regions-n4.png) |
| :-: | :-: | :-: |
| 2 discs: the incircle and a corner disc at the sharpest angle | 3 discs: 1+1 (purple, 39%), 2+0 (red, 61%) | 4 discs: 1+1+1 (purple, 8%), 2+1+0 (red, 48%), 3+0+0 (light, 44%) |

And the fraction of the triangle that the optimal packing covers, for one to four discs (at most
0.605, 0.697, 0.762 and 0.806):

| ![Density, one disc](figures/density-n1.png) | ![Density, two discs](figures/density-n2.png) | ![Density, three discs](figures/density-n3.png) | ![Density, four discs](figures/density-n4.png) |
| :-: | :-: | :-: | :-: |
| 1 disc | 2 discs | 3 discs | 4 discs |

## The proof

1. **Reduction.** An optimal packing exists. If one of its discs has radius 0, the case of n − 1
   discs applies.
2. **Rigidity.** No disc of an optimal packing can move and grow on its own, and the packing cannot
   be flexed: moving it both ways along a flex keeps it a packing, so by optimality the radii cannot
   change, and then the disc furthest in the direction of motion would have nothing holding it. So
   the contact equations have only the zero solution, and there are at least 3n contacts. (Lean never needs planarity: counting and a few separation lemmas do its job.)
3. **The case tree.** The contacts of four discs are encoded as a small bit pattern. Lean's kernel
   checks all 21,120 patterns: the 1,487 that pass the counts each come with a certificate that names
   one of 20 leaf lemmas.
4. **The leaves.** 7 of them show that a pattern cannot occur (for example: of four discs touching
   each other, one touches no side; of three pairwise touching discs on a side, the middle one is
   enclosed by the other two and the side). The other 13 compare an arrangement with the greedy value by polynomial
   inequalities in t, checked with exact rational certificates; the hardest, three corner discs, two
   of them kept apart by a fourth disc on their common side, by a branch and bound over boxes of shapes
   and disc sizes.

Numerically, the closest competitor of the greedy placement for four discs is the incircle with two
corner discs and the gap disc beside one of them: 0.72% less area, at angles of about 46.73°, 46.73°
and 86.53°.

## What you need to trust

Lean checks every proof. What a reader has to check is that the theorems say what they should. The
Euclidean statement uses only Mathlib notions and four short definitions from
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

`Plane` is `EuclideanSpace ℝ (Fin 2)`. `chainValue t m` is the area, in units of πρ², of the incircle
and the first `m X` discs of the chain in each corner X, and `greedyValue t n` the largest of these
with n − 1 chain discs in all. That the greedy placement is this chain packing for n ≤ 4 is a short
argument on paper (sketched in [`lean/Definitions/Greedy.lean`](lean/Definitions/Greedy.lean)),
checked numerically by [`scripts/sweep_greedy.py`](scripts/sweep_greedy.py) and not
part of the Lean proof; the theorem `isGreatest_four` fixes the optimum without it.

The proofs work with an equivalent normal form (incircle at the origin, the t's as coordinates,
[`lean/Definitions/`](lean/Definitions/)), and `euclideanMelissen_iff` proves the two forms
equivalent. [`lean/README.md`](lean/README.md) has the details, the layout of the proof, and how to
audit it.

## Repository structure

| path | contents |
|---|---|
| [`lean/`](lean/) | the Lean proof: `Definitions/` (what to trust), `Modules/` (the proof), `Results/` (the theorems), and the generators of its certificates |
| [`src/malfatti/`](src/malfatti/) | Python: the parametrisation, chain, gap and Malfatti discs, the greedy algorithm, contact graphs and solving them |
| [`scripts/`](scripts/) | the figures, the animations and the sweeps |
| [`tests/`](tests/) | tests of the Python package |
| [`figures/`](figures/), [`media/`](media/) | the pictures and animations |
| [`data/`](data/) | the numbers behind the figures, the outputs of the sweeps, and the contact types |

## On AI usage

The starting point was my numerical toolkit: the parametrisation, the contact graphs and the sweeps
that showed where each arrangement is optimal. The Lean proof (about 22,000 lines in 130 files) and
the Python in this repository were written by AI.

## Reproducing

### Requirements

* Linux on x86-64.
* [elan](https://github.com/leanprover/elan), Lean's installer: it installs the toolchain in
  `lean/lean-toolchain` (Lean 4.34.1) when it is first needed. Mathlib is pinned to `v4.34.1`
  (commit `d13f23b7`) in `lean/lake-manifest.json`.
* [uv](https://docs.astral.sh/uv/) for Python (3.11, in `.python-version`; the packages are locked in
  `uv.lock`: numpy 2.4.6, scipy 1.17.1, matplotlib 3.11.2, pillow 13.0.0).
* ffmpeg with libx264 and libvpx-vp9, only for the animations (6.1.1 was used).
* About 10 GB of disk for Mathlib and the build, and 4 GB of memory for the largest Lean process.

### The Lean proof

```
git clone https://github.com/bence-hervay/malfatti
cd malfatti/lean
lake exe cache get                      # Mathlib's compiled files
lake build                              # prints the axioms of the main theorems at the end
python3 scripts/check.py --leanchecker  # screen the sources, audit the constants, replay every module
```

On a virtual machine with 2 vCPUs and 7.7 GiB of memory, the build took 31 minutes and the check
16 more. [`lean/README.md`](lean/README.md) has the details, and how to regenerate the certificate
files from their generators in `lean/generators/`.

### The figures, animations and sweeps

```
uv sync
uv run pytest                                      # 52 tests, under a minute
uv run python scripts/figures.py all               # figures/ and their numbers in data/, about 30 s
uv run python scripts/animations.py all            # media/, about 6 minutes
uv run python scripts/history.py                   # the Malfatti numbers above, data/history*.tsv
uv run python scripts/contact_classes.py           # data/contact_classes.tsv
uv run python scripts/sweep_greedy.py              # greedy algorithm = best chain packing, n <= 4
uv run python scripts/sweep_contact_graphs.py      # every contact graph on a grid of shapes, n <= 4
```

The sweeps take about half a minute and four to six minutes. `sweep_greedy.py` runs the literal
greedy algorithm on 115,931 shapes and finds it equal to the best chain packing for n ≤ 4 (to 1e-15);
for five discs it first takes a gap disc, on 3.6% of the shapes, around the equilateral triangle. `sweep_contact_graphs.py` solves
every contact graph of n ≤ 4 discs on 1,711 shapes: the best one is always the greedy one.

## Licence

Copyright 2026 Bence Hervay. Licensed under the [Apache License 2.0](LICENSE).
