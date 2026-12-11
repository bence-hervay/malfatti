import Mathlib.Geometry.Euclidean.Incenter
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Melissen's conjecture in plain Euclidean geometry

This statement uses only standard Mathlib notions:

* a triangle is three affinely independent points `A B C` of the Euclidean plane
  `EuclideanSpace ℝ (Fin 2)`; the solid triangle is `convexHull ℝ {A, B, C}`;
* a disc is a closed ball `Metric.closedBall c r` with `0 ≤ r`, of area `π r²`;
  "non-overlapping" means that the open balls are disjoint (discs may touch);
* the angles are `EuclideanGeometry.angle` (`∠ B A C` is the angle at `A`), and the scale is
  Mathlib's inradius `Affine.Simplex.inradius`.

**The greedy value.** For an angle `X` put `t_X = tan ((π - X) / 4) ∈ (0, 1)`. The chain of discs
inscribed in the corner of angle `X`, starting from the incircle and with each disc tangent to the
previous one and to both sides of the corner, has radii `ρ t_X ^ (2j)`, `j = 0, 1, 2, …`
(`ρ` the inradius). Keeping the incircle and the first `m_X` discs of each corner chain gives total
area `π ρ² (1 + ∑_X ∑_{j=1}^{m_X} t_X ^ (4j))`. `greedyValue t n` is the largest of these values with
`∑ m_X = n - 1`. For `n ≤ 4` discs the greedy packing (each disc the largest one that still fits) is
such a chain packing, so `greedyValue` is its area; this is a short argument on paper, checked
numerically and not part of the Lean proof (see `Definitions.Greedy`). From five discs on the greedy
packing also uses discs that are not in a corner chain, so `greedyValue` is the greedy area only for
`n ≤ 4`.

**Melissen's conjecture** (1997) says that the greedy packing has the largest total area. For
`n ≤ 4`, by the remark above, it reads `EuclideanMelissen n` below. Known before: `n = 1` (the
incircle), `n = 2` (Andreatta–Bezdek–Boroński 2011), `n = 3` (Zalgaller–Los' 1994). `Results` proves
`EuclideanMelissen n` for `n = 1, 2, 3, 4`.

`Modules.Euclidean.Converse` proves `euclideanMelissen_iff : EuclideanMelissen n ↔
Malfatti.MelissenConjecture n` (the normal form of `Definitions.Melissen`, which the proofs target),
and `exists_greedy_euclidean`: in every triangle some `n` discs reach the bound. So for `n ≤ 4`,
where `Results` proves `EuclideanMelissen n`, the bound is the exact optimum, not an over-estimate.
-/

namespace Malfatti.Statement

open EuclideanGeometry Real

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The tan-quarter coordinate `tan ((π - X) / 4)` of an angle `X`. -/
noncomputable def tanQuarter (X : ℝ) : ℝ := Real.tan ((π - X) / 4)

/-- The total area, in units of `π ρ²` (`ρ` the inradius), of the incircle together with the first
`m X` discs of the chain in each corner `X`: `1 + ∑_X ∑_{j=1}^{m X} t_X ^ (4j)`, where `t X` is the
tan-quarter coordinate of the angle at corner `X`. -/
noncomputable def chainValue (t : Fin 3 → ℝ) (m : Fin 3 → ℕ) : ℝ :=
  1 + ∑ X, ∑ j ∈ Finset.Icc 1 (m X), t X ^ (4 * j)

/-- The greedy value for `n` discs (`n ≤ 4`), in units of `π ρ²`: the largest `chainValue t m` with
`m` placing `n - 1` discs into the corner chains (`0` for `n = 0`). -/
noncomputable def greedyValue (t : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ⨆ m : {m : Fin 3 → ℕ // ∑ X, m X + 1 = n}, chainValue t m

/-- **Melissen's conjecture for `n ≤ 4` discs.** Let `ABC` be a triangle with inradius `ρ` and
let `n` closed discs with pairwise disjoint interiors lie in it. Then their total area is at most
`π ρ² · greedyValue t n`, the area of the best corner-chain packing (for `n ≤ 4` the greedy packing),
where `t` lists the tan-quarter coordinates `tan ((π - X) / 4)` of the angles `X` at `A`, `B`, `C`. -/
def EuclideanMelissen (n : ℕ) : Prop :=
  ∀ (A B C : Plane) (hABC : AffineIndependent ℝ ![A, B, C]) (c : Fin n → Plane) (r : Fin n → ℝ),
    (∀ i, 0 ≤ r i) →
    (∀ i, Metric.closedBall (c i) (r i) ⊆ convexHull ℝ {A, B, C}) →
    (Pairwise fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) →
    ∑ i, π * r i ^ 2 ≤
      π * (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Plane).inradius ^ 2 *
        greedyValue ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] n

end Malfatti.Statement
