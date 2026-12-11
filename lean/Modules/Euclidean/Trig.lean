import Modules.Basic.Triangle
import Definitions.Euclidean

/-!
# Tan-quarter coordinates of actual angles

For an angle `X ∈ (0, π)` put `φ = (π - X) / 4 ∈ (0, π/4)` and `t = tan φ = tanQuarter X`. Then
* `0 < t < 1`;
* `cos4 t = cos (4 φ) = - cos X` and `sin4 t = sin (4 φ) = sin X`, where `cos4`, `sin4` are the
  rational functions of `Modules.Basic.Triangle`;
* if three angles add up to `π`, their tan-quarter coordinates satisfy `t₀ t₁ + t₁ t₂ + t₂ t₀ = 1`
  (the quarter-angles `φ` add up to `π/2`).

So the three angles of a Euclidean triangle give a `Modules.Basic.Triangle` (`triangleOfAngles`).
-/

namespace Malfatti.Statement

open Real

/-- `cos4` is the cosine of the quadruple angle, in terms of the tangent. -/
lemma cos4_tan {φ : ℝ} (h : cos φ ≠ 0) : cos4 (tan φ) = cos (4 * φ) := by
  have hc : 0 < cos φ ^ 2 + sin φ ^ 2 := by positivity
  have key : cos4 (sin φ / cos φ)
      = ((cos φ ^ 2 - sin φ ^ 2) ^ 2 - 4 * sin φ ^ 2 * cos φ ^ 2) / (cos φ ^ 2 + sin φ ^ 2) ^ 2 := by
    unfold cos4; field_simp
  rw [tan_eq_sin_div_cos, key, cos_sq_add_sin_sq, one_pow, div_one]
  have e : 4 * φ = 2 * φ + 2 * φ := by ring
  rw [e, cos_add, sin_two_mul, cos_two_mul]
  linear_combination (1 + sin φ ^ 2 - 3 * cos φ ^ 2) * sin_sq_add_cos_sq φ

/-- `sin4` is the sine of the quadruple angle, in terms of the tangent. -/
lemma sin4_tan {φ : ℝ} (h : cos φ ≠ 0) : sin4 (tan φ) = sin (4 * φ) := by
  have hc : 0 < cos φ ^ 2 + sin φ ^ 2 := by positivity
  have key : sin4 (sin φ / cos φ)
      = 4 * sin φ * cos φ * (cos φ ^ 2 - sin φ ^ 2) / (cos φ ^ 2 + sin φ ^ 2) ^ 2 := by
    unfold sin4; field_simp
  rw [tan_eq_sin_div_cos, key, cos_sq_add_sin_sq, one_pow, div_one]
  have e : 4 * φ = 2 * φ + 2 * φ := by ring
  rw [e, sin_add, sin_two_mul, cos_two_mul]
  linear_combination (-4 * sin φ * cos φ) * sin_sq_add_cos_sq φ

/-- If `a + b + c = π/2` then `tan a tan b + tan b tan c + tan c tan a = 1`. -/
lemma tan_mul_add_of_add_eq {a b c : ℝ} (h : a + b + c = π / 2) (ha : cos a ≠ 0) (hb : cos b ≠ 0)
    (hc : cos c ≠ 0) : tan a * tan b + tan b * tan c + tan c * tan a = 1 := by
  have h0 : cos (a + b + c) = 0 := by rw [h, cos_pi_div_two]
  rw [cos_add, cos_add, sin_add] at h0
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp
  linear_combination -h0

section tanQuarter

variable {X : ℝ}

lemma quarter_pos (hX : X < π) : 0 < (π - X) / 4 := by linarith

lemma quarter_lt (hX : 0 < X) : (π - X) / 4 < π / 4 := by linarith

lemma cos_quarter_pos (h0 : 0 < X) (hπ : X < π) : 0 < cos ((π - X) / 4) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma tanQuarter_pos (h0 : 0 < X) (hπ : X < π) : 0 < tanQuarter X :=
  tan_pos_of_pos_of_lt_pi_div_two (quarter_pos hπ) (by linarith [pi_pos])

lemma tanQuarter_lt_one (h0 : 0 < X) (hπ : X < π) : tanQuarter X < 1 := by
  rw [← tan_pi_div_four]
  exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
    (quarter_lt h0)

lemma cos4_tanQuarter (h0 : 0 < X) (hπ : X < π) : cos4 (tanQuarter X) = - cos X := by
  rw [tanQuarter, cos4_tan (cos_quarter_pos h0 hπ).ne', ← cos_pi_sub]
  congr 1; ring

lemma sin4_tanQuarter (h0 : 0 < X) (hπ : X < π) : sin4 (tanQuarter X) = sin X := by
  rw [tanQuarter, sin4_tan (cos_quarter_pos h0 hπ).ne', ← sin_pi_sub X]
  congr 1; ring

end tanQuarter

/-- If three angles in `(0, π)` add up to `π`, their tan-quarter coordinates satisfy the shape
relation `t₀ t₁ + t₁ t₂ + t₂ t₀ = 1`. -/
lemma tanQuarter_rel {X Y Z : ℝ} (hX : 0 < X ∧ X < π) (hY : 0 < Y ∧ Y < π) (hZ : 0 < Z ∧ Z < π)
    (h : X + Y + Z = π) :
    tanQuarter X * tanQuarter Y + tanQuarter Y * tanQuarter Z + tanQuarter Z * tanQuarter X = 1 :=
  tan_mul_add_of_add_eq (by linarith) (cos_quarter_pos hX.1 hX.2).ne'
    (cos_quarter_pos hY.1 hY.2).ne' (cos_quarter_pos hZ.1 hZ.2).ne'

/-- The shape of a triangle with angles `X 0, X 1, X 2` (in `(0, π)`, adding up to `π`). -/
noncomputable def triangleOfAngles (X : Fin 3 → ℝ) (hpos : ∀ i, 0 < X i) (hlt : ∀ i, X i < π)
    (hsum : X 0 + X 1 + X 2 = π) : Triangle where
  t i := tanQuarter (X i)
  pos i := tanQuarter_pos (hpos i) (hlt i)
  lt_one i := tanQuarter_lt_one (hpos i) (hlt i)
  angle_sum := tanQuarter_rel ⟨hpos 0, hlt 0⟩ ⟨hpos 1, hlt 1⟩ ⟨hpos 2, hlt 2⟩ hsum

@[simp] lemma triangleOfAngles_t (X : Fin 3 → ℝ) (hpos : ∀ i, 0 < X i) (hlt : ∀ i, X i < π)
    (hsum : X 0 + X 1 + X 2 = π) (i : Fin 3) :
    (triangleOfAngles X hpos hlt hsum).t i = tanQuarter (X i) := rfl

end Malfatti.Statement
