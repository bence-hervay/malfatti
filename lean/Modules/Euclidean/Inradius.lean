import Modules.Euclidean.Plane

/-!
# The inradius of a triangle in coordinates

Mathlib defines the inradius of a simplex through its heights: `inradius = (∑ᵢ 1 / hᵢ)⁻¹`.
In the plane the height from vertex `i` times the opposite side is twice the area `|D|`, where
`D = (P₁ - P₀) × (P₂ - P₀)` (`height_mul_norm`). Hence

  `inradius = |D| / (ℓ₀ + ℓ₁ + ℓ₂)`,

with `ℓᵢ` the side opposite vertex `i` (`inradius_eq`).
-/

namespace Malfatti.Statement

open EuclideanGeometry Real
open scoped RealInnerProductSpace

/-- Height from vertex `i` times the opposite side equals `|D|`, twice the area. -/
lemma height_mul_norm (s : Affine.Triangle ℝ Plane) (i : Fin 3) :
    s.height i * ‖s.points (i + 2) - s.points (i + 1)‖ =
      |cross (s.points (i + 1) - s.points i) (s.points (i + 2) - s.points i)| := by
  have h1 : i ≠ i + 1 := by fin_cases i <;> decide
  have h2 : i ≠ i + 2 := by fin_cases i <;> decide
  have e1 : ⟪s.points (i + 1) - s.altitudeFoot i, s.points i - s.altitudeFoot i⟫ = 0 :=
    s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero h1
  have e2 : ⟪s.points (i + 2) - s.altitudeFoot i, s.points i - s.altitudeFoot i⟫ = 0 :=
    s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero h2
  have hpos : 0 < s.height i := s.height_pos i
  have hh2 : s.height i ^ 2 = (s.points i 0 - s.altitudeFoot i 0) ^ 2
      + (s.points i 1 - s.altitudeFoot i 1) ^ 2 := by
    rw [Affine.Simplex.height, dist_sq_eq]
  have hl2 := norm_sub_sq (s.points (i + 2)) (s.points (i + 1))
  set P := s.points i
  set Q := s.points (i + 1)
  set R := s.points (i + 2)
  set F := s.altitudeFoot i
  set h := s.height i
  set ℓ := ‖R - Q‖
  simp only [inner_eq, PiLp.sub_apply] at e1 e2
  -- `u = Q - F`, `v = R - F` are both orthogonal to `w = P - F`, so they are parallel
  have huv : ((Q 0 - F 0) * (R 1 - F 1) - (Q 1 - F 1) * (R 0 - F 0)) * h ^ 2 = 0 := by
    rw [hh2]
    linear_combination ((P 0 - F 0) * (R 1 - F 1) - (P 1 - F 1) * (R 0 - F 0)) * e1
      + ((Q 0 - F 0) * (P 1 - F 1) - (Q 1 - F 1) * (P 0 - F 0)) * e2
  have huv0 : (Q 0 - F 0) * (R 1 - F 1) - (Q 1 - F 1) * (R 0 - F 0) = 0 := by
    rcases mul_eq_zero.1 huv with h' | h'
    · exact h'
    · exact absurd h' (pow_pos hpos 2).ne'
  have hsq : (h * ℓ) ^ 2 = cross (Q - P) (R - P) ^ 2 := by
    rw [mul_pow, hh2, hl2]
    simp only [cross, PiLp.sub_apply]
    linear_combination
      ((P 0 - F 0) * (R 0 - Q 0) + (P 1 - F 1) * (R 1 - Q 1)) * (e2 - e1)
      - ((Q 0 - F 0) * (R 1 - F 1) - (Q 1 - F 1) * (R 0 - F 0)
        - 2 * ((P 0 - F 0) * (R 1 - Q 1) - (P 1 - F 1) * (R 0 - Q 0))) * huv0
  have hnn : 0 ≤ h * ℓ := mul_nonneg hpos.le (norm_nonneg _)
  rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq_eq_abs]

/-- Twice the signed area of a triangle `s`, `(P₁ - P₀) × (P₂ - P₀)`. -/
noncomputable def area2 (s : Affine.Triangle ℝ Plane) : ℝ :=
  cross (s.points 1 - s.points 0) (s.points 2 - s.points 0)

/-- The side of `s` opposite vertex `i`. -/
noncomputable def side (s : Affine.Triangle ℝ Plane) (i : Fin 3) : ℝ :=
  ‖s.points (i + 2) - s.points (i + 1)‖

lemma cross_rotate (s : Affine.Triangle ℝ Plane) (i : Fin 3) :
    cross (s.points (i + 1) - s.points i) (s.points (i + 2) - s.points i) = area2 s := by
  fin_cases i <;> simp [area2, cross] <;> ring

lemma height_mul_side (s : Affine.Triangle ℝ Plane) (i : Fin 3) :
    s.height i * side s i = |area2 s| := by
  rw [side, height_mul_norm, cross_rotate]

lemma side_pos (s : Affine.Triangle ℝ Plane) (i : Fin 3) : 0 < side s i := by
  have h := height_mul_side s i
  have hh := s.height_pos i
  rcases (norm_nonneg (s.points (i + 2) - s.points (i + 1))).lt_or_eq with h' | h'
  · exact h'
  · -- a degenerate side would make the area, hence the height, zero
    exfalso
    have hne : s.points (i + 2) ≠ s.points (i + 1) := by
      intro e
      have := s.independent.injective e
      fin_cases i <;> simp_all
    exact hne (sub_eq_zero.1 (norm_eq_zero.1 h'.symm))

lemma area2_ne_zero (s : Affine.Triangle ℝ Plane) : area2 s ≠ 0 := by
  have h := height_mul_side s 0
  have := mul_pos (s.height_pos 0) (side_pos s 0)
  intro h0
  rw [h0, abs_zero] at h
  linarith

/-- **The inradius in coordinates**: `|D| / (ℓ₀ + ℓ₁ + ℓ₂)`. -/
lemma inradius_eq (s : Affine.Triangle ℝ Plane) :
    s.inradius = |area2 s| / (side s 0 + side s 1 + side s 2) := by
  have hD : 0 < |area2 s| := abs_pos.2 (area2_ne_zero s)
  have hh : ∀ i, s.height i = |area2 s| / side s i := fun i =>
    (eq_div_iff (side_pos s i).ne').2 (height_mul_side s i)
  have h0 := side_pos s 0
  have h1 := side_pos s 1
  have h2 := side_pos s 2
  have hsum : ∑ i, s.excenterWeightsUnnorm ∅ i = (side s 0 + side s 1 + side s 2) / |area2 s| := by
    simp only [Affine.Simplex.excenterWeightsUnnorm_empty_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, hh, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, inv_div]
    field_simp
    ring
  rw [Affine.Simplex.inradius_eq_abs_inv_sum, hsum, inv_div,
    abs_of_pos (div_pos hD (by linarith))]

end Malfatti.Statement
