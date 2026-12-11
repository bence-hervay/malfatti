import Modules.Euclidean.NormalForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Every shape is the shape of a Euclidean triangle

For a shape `T` put `Xᵢ = π - 4 arctan tᵢ ∈ (0, π)`. The relation `t₀ t₁ + t₁ t₂ + t₂ t₀ = 1`
says `arctan t₀ + arctan t₁ + arctan t₂ = π / 2`, i.e. `X₀ + X₁ + X₂ = π`. The triangle

  `A = (0, 0)`, `B = (1, 0)`, `C = s (cos X₀, sin X₀)` with `s = sin X₁ / sin (X₀ + X₁)`

has angle `X₀` at `A` and `X₁` at `B` (because `C - B = u (- cos X₁, sin X₁)` with
`u = sin X₀ / sin (X₀ + X₁)`), hence `X₂` at `C`; its tan-quarter coordinates are `tᵢ`.
-/

namespace Malfatti.Statement

open EuclideanGeometry Real

/-- The angle `π - 4 arctan t` whose tan-quarter coordinate is `t`. -/
noncomputable def angleOfT (t : ℝ) : ℝ := π - 4 * arctan t

lemma tanQuarter_angleOfT (t : ℝ) : tanQuarter (angleOfT t) = t := by
  rw [tanQuarter, angleOfT, show (π - (π - 4 * arctan t)) / 4 = arctan t by ring, tan_arctan]

lemma angleOfT_mem {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < angleOfT t ∧ angleOfT t < π := by
  have ha : 0 < arctan t := arctan_pos.2 h0
  have hb : arctan t < π / 4 := by rw [← arctan_one]; exact arctan_strictMono h1
  constructor <;> unfold angleOfT <;> linarith

lemma arctan_sum (T : Triangle) : arctan (T.t 0) + arctan (T.t 1) + arctan (T.t 2) = π / 2 := by
  have h := T.angle_sum
  have p0 := T.pos 0
  have p1 := T.pos 1
  have p2 := T.pos 2
  have hlt : T.t 0 * T.t 1 < 1 := by nlinarith
  rw [arctan_add hlt]
  have e : (T.t 0 + T.t 1) / (1 - T.t 0 * T.t 1) = (T.t 2)⁻¹ := by
    rw [div_eq_iff (sub_pos.2 hlt).ne', eq_comm, inv_mul_eq_iff_eq_mul₀ p2.ne']
    linear_combination -h
  rw [e, arctan_inv_of_pos p2]
  ring

lemma angleOfT_sum (T : Triangle) :
    angleOfT (T.t 0) + angleOfT (T.t 1) + angleOfT (T.t 2) = π := by
  have := arctan_sum T
  unfold angleOfT
  linarith

/-- The cosine of the angle at `p₂` determines the angle. -/
lemma angle_eq_of_cos_eq {p₁ p₂ p₃ : Plane} {X : ℝ} (h0 : 0 ≤ X) (hπ : X ≤ π)
    (h : cos (∠ p₁ p₂ p₃) = cos X) : ∠ p₁ p₂ p₃ = X :=
  injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨h0, hπ⟩ h

/-- **Every shape is realised by a Euclidean triangle.** -/
theorem exists_triangle_of_shape (T : Triangle) :
    ∃ (A B C : Plane) (_ : AffineIndependent ℝ ![A, B, C]),
      ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] = T.t := by
  set X0 := angleOfT (T.t 0)
  set X1 := angleOfT (T.t 1)
  set X2 := angleOfT (T.t 2)
  obtain ⟨h00, h0π⟩ := angleOfT_mem (T.pos 0) (T.lt_one 0)
  obtain ⟨h10, h1π⟩ := angleOfT_mem (T.pos 1) (T.lt_one 1)
  obtain ⟨h20, h2π⟩ := angleOfT_mem (T.pos 2) (T.lt_one 2)
  have hsum : X0 + X1 + X2 = π := angleOfT_sum T
  have hS : 0 < sin (X0 + X1) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs0 : 0 < sin X0 := sin_pos_of_pos_of_lt_pi h00 h0π
  have hs1 : 0 < sin X1 := sin_pos_of_pos_of_lt_pi h10 h1π
  set s := sin X1 / sin (X0 + X1) with hsdef
  set u := sin X0 / sin (X0 + X1) with hudef
  have hs : 0 < s := div_pos hs1 hS
  have hu : 0 < u := div_pos hs0 hS
  -- `C - B = u (-cos X₁, sin X₁)`
  have hCB0 : s * cos X0 - 1 = -(u * cos X1) := by
    have hSinv : sin (X0 + X1) * (sin (X0 + X1))⁻¹ = 1 := mul_inv_cancel₀ hS.ne'
    rw [hsdef, hudef, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination hSinv - (sin (X0 + X1))⁻¹ * sin_add X0 X1
  have hCB1 : s * sin X0 = u * sin X1 := by
    rw [hsdef, hudef]; ring
  let A : Plane := !₂[0, 0]
  let B : Plane := !₂[1, 0]
  let C : Plane := !₂[s * cos X0, s * sin X0]
  have hA0 : A 0 = 0 := rfl
  have hA1 : A 1 = 0 := rfl
  have hB0 : B 0 = 1 := rfl
  have hB1 : B 1 = 0 := rfl
  have hC0 : C 0 = s * cos X0 := rfl
  have hC1 : C 1 = s * sin X0 := rfl
  have hnBA : ‖B - A‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sub_sq, hA0, hA1, hB0, hB1]; ring
  have hnCA : ‖C - A‖ = s := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hs.le, norm_sub_sq, hA0, hA1, hC0, hC1]
    linear_combination s ^ 2 * sin_sq_add_cos_sq X0
  have hnAB : ‖A - B‖ = 1 := by rw [norm_sub_rev, hnBA]
  have hnCB : ‖C - B‖ = u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hu.le, norm_sub_sq, hB0, hB1, hC0, hC1, hCB0, sub_zero, hCB1]
    linear_combination u ^ 2 * sin_sq_add_cos_sq X1
  -- the angle at `A`
  have hangA : ∠ B A C = X0 := by
    apply angle_eq_of_cos_eq h00.le h0π.le
    rw [cos_angle_eq, inner_eq, hnBA, hnCA, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      PiLp.sub_apply, hA0, hA1, hB0, hB1, hC0, hC1,
      div_eq_iff (by rw [one_mul]; exact hs.ne')]
    ring
  -- the angle at `B`
  have hangB : ∠ A B C = X1 := by
    apply angle_eq_of_cos_eq h10.le h1π.le
    rw [cos_angle_eq, inner_eq, hnAB, hnCB, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      PiLp.sub_apply, hA0, hA1, hB0, hB1, hC0, hC1, hCB0,
      div_eq_iff (by rw [one_mul]; exact hu.ne')]
    ring
  -- the triangle is not degenerate
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_iff_not_collinear_set]
    have e : ({A, B, C} : Set Plane) = {B, A, C} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [e, collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
    rintro (h | h | h | h)
    · exact absurd (congrArg (fun p : Plane => p 0) h) (by norm_num [hA0, hB0])
    · exact absurd (congrArg (fun p : Plane => p 1) h)
        (by simp only [hC1, hA1]; exact (mul_pos hs hs0).ne')
    · rw [hangA] at h; linarith
    · rw [hangA] at h; linarith
  have hangC : ∠ A C B = X2 := by
    have := angle_sum hABC
    rw [hangA, hangB] at this
    linarith
  refine ⟨A, B, C, hABC, ?_⟩
  funext i
  fin_cases i
  · show tanQuarter (∠ B A C) = T.t 0
    rw [hangA, tanQuarter_angleOfT]
  · show tanQuarter (∠ A B C) = T.t 1
    rw [hangB, tanQuarter_angleOfT]
  · show tanQuarter (∠ A C B) = T.t 2
    rw [hangC, tanQuarter_angleOfT]

end Malfatti.Statement
