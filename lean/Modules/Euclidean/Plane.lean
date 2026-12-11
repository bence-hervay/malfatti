import Definitions.Euclidean
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Coordinates in the Euclidean plane

Everything about the plane `EuclideanSpace ℝ (Fin 2)` that the bridge needs, in coordinates
`p 0, p 1`:
* inner product, norm and distance in coordinates; the cross product `cross u v` (twice the signed
  area of the triangle `0, u, v`);
* cosine and sine of an unoriented angle `∠ p₁ p₂ p₃` through inner and cross products;
* a solid triangle lies on the inner side of each side line (`convexHull_subset_side`); a closed
  disc inside the triangle keeps its radius away from each side line (`radius_le_of_subset`);
* two non-degenerate discs with disjoint interiors have centres at least `r + r'` apart.
-/

namespace Malfatti.Statement

open EuclideanGeometry Real
open scoped RealInnerProductSpace

/-- The cross product `u × v = u₀ v₁ - u₁ v₀` of two plane vectors. -/
def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

lemma inner_eq (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma norm_sq_eq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma dist_sq_eq (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq, PiLp.sub_apply, PiLp.sub_apply]

lemma norm_sub_sq (p q : Plane) : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [norm_sq_eq, PiLp.sub_apply, PiLp.sub_apply]

/-- The cosine of the angle at `p₂`, by the inner product. -/
lemma cos_angle_eq (p₁ p₂ p₃ : Plane) :
    cos (∠ p₁ p₂ p₃) = ⟪p₁ - p₂, p₃ - p₂⟫ / (‖p₁ - p₂‖ * ‖p₃ - p₂‖) :=
  InnerProductGeometry.cos_angle _ _

/-- The sine of the angle at `p₂`, by the cross product. -/
lemma sin_angle_mul_eq (p₁ p₂ p₃ : Plane) :
    sin (∠ p₁ p₂ p₃) * (‖p₁ - p₂‖ * ‖p₃ - p₂‖) = |cross (p₁ - p₂) (p₃ - p₂)| := by
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm, ← Real.sqrt_sq_eq_abs]
  congr 1
  simp only [inner_eq, cross]
  ring

/-- The solid triangle `PQR` lies on the side of the line `QR` where `P` is:
`D · ((R - Q) × (p - Q)) ≥ 0` with `D = (Q - P) × (R - P)`. -/
lemma convexHull_subset_side (P Q R : Plane) :
    convexHull ℝ {P, Q, R} ⊆
      {p | 0 ≤ cross (Q - P) (R - P) * cross (R - Q) (p - Q)} := by
  refine convexHull_min ?_ ?_
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    simp only [Set.mem_ofPred_eq]
    rcases hp with rfl | rfl | rfl
    · have : cross (R - Q) (p - Q) = cross (Q - p) (R - p) := by
        simp only [cross, PiLp.sub_apply]; ring
      rw [this]; exact mul_self_nonneg _
    · simp [cross]
    · simp only [cross, PiLp.sub_apply]
      have : (p 0 - Q 0) * (p 1 - Q 1) - (p 1 - Q 1) * (p 0 - Q 0) = 0 := by ring
      rw [this, mul_zero]
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have e : cross (Q - P) (R - P) * cross (R - Q) (a • x + b • y - Q)
        = a * (cross (Q - P) (R - P) * cross (R - Q) (x - Q))
          + b * (cross (Q - P) (R - P) * cross (R - Q) (y - Q)) := by
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    rw [e]
    positivity

/-- A closed disc inside the triangle `PQR` keeps its radius away from the line `QR`:
`r ‖R - Q‖ |D| ≤ D · ((R - Q) × (c - Q))` with `D = (Q - P) × (R - P) ≠ 0`. -/
lemma radius_le_of_subset {P Q R c : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hD : cross (Q - P) (R - P) ≠ 0) (hQR : Q ≠ R)
    (h : Metric.closedBall c r ⊆ convexHull ℝ {P, Q, R}) :
    r * ‖R - Q‖ * |cross (Q - P) (R - P)| ≤ cross (Q - P) (R - P) * cross (R - Q) (c - Q) := by
  set D := cross (Q - P) (R - P) with hDdef
  set ℓ := ‖R - Q‖ with hℓ
  have hℓpos : 0 < ℓ := norm_pos_iff.2 (sub_ne_zero.2 hQR.symm)
  have hℓsq : ℓ ^ 2 = (R 0 - Q 0) ^ 2 + (R 1 - Q 1) ^ 2 := norm_sub_sq R Q
  have hDabs : 0 < |D| := abs_pos.2 hD
  have hDsq : |D| ^ 2 = D ^ 2 := sq_abs D
  set k := D / (|D| * ℓ) with hk
  -- the point of the disc deepest towards the line `QR`
  let q : Plane := !₂[c 0 + r * k * (R 1 - Q 1), c 1 - r * k * (R 0 - Q 0)]
  have hq0 : q 0 = c 0 + r * k * (R 1 - Q 1) := rfl
  have hq1 : q 1 = c 1 - r * k * (R 0 - Q 0) := rfl
  have hk2 : k ^ 2 * ℓ ^ 2 = 1 := by
    rw [hk, div_pow, mul_pow, ← hDsq]; field_simp
  have hqmem : q ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall]
    have hd2 : dist q c ^ 2 = r ^ 2 := by
      rw [dist_sq_eq, hq0, hq1]
      linear_combination r ^ 2 * hk2 - r ^ 2 * k ^ 2 * hℓsq
    nlinarith [dist_nonneg (x := q) (y := c)]
  have hside := convexHull_subset_side P Q R (h hqmem)
  simp only [Set.mem_ofPred_eq] at hside
  have e : D * cross (R - Q) (q - Q) = D * cross (R - Q) (c - Q) - r * ℓ * |D| := by
    simp only [cross, PiLp.sub_apply, hq0, hq1]
    have hkD : D * k * ℓ ^ 2 = ℓ * |D| := by
      rw [hk, show D * (D / (|D| * ℓ)) * ℓ ^ 2 = (D * D) / (|D| * ℓ) * ℓ ^ 2 by ring,
        ← abs_mul_abs_self D]
      field_simp
    linear_combination (-r) * hkD + r * D * k * hℓsq
  linarith

/-- Two discs of positive radii with disjoint interiors have centres at least `r + r'` apart. -/
lemma add_le_dist_of_disjoint {c c' : Plane} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : Disjoint (Metric.ball c r) (Metric.ball c' r')) : r + r' ≤ dist c c' :=
  (disjoint_ball_ball_iff hr hr').1 h

end Malfatti.Statement
