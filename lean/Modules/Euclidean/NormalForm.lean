import Modules.Euclidean.Trig
import Modules.Euclidean.Inradius
import Modules.Euclidean.Hull
import Modules.Basic.Disc
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Every triangle is similar to a normalised one

Let `ABC` be a triangle with `D = (B - A) × (C - A) ≠ 0`, sides `ℓ₀ = |BC|`, `ℓ₁ = |CA|`,
`ℓ₂ = |AB|`, perimeter `L`, inradius `ρ = |D| / L` and incentre `I = (ℓ₀ A + ℓ₁ B + ℓ₂ C) / L`.
The similarity

  `p ↦ (X p, Y p) = (1 - δ₀(p) / ρ, ⟪C - B, p - I⟫ / (ℓ₀ ρ))`,

where `δ₀(p)` is the signed distance from `p` to the line `BC` (positive inside), maps the
incircle to the unit circle at the origin and the line `BC` to the line `x = 1`. The other two
side lines go to `⟪u i, ·⟫ = 1` with the normals `u i = Triangle.normal i` of the shape `T` given
by the angles: this is where `cos4 t = - cos X` and `sin4 t = sin X` enter (`claim₁`, `claim₂`).

`exists_normalForm` packages this: a closed disc of radius `r` inside `ABC` becomes a disc of
radius `r / ρ` inside the normalised triangle (`Disc.Inside T`), and distances scale by `1 / ρ`.
The cofactors of the polynomial identities behind it were found by computer algebra (division modulo the
relations `lᵢ² = |dᵢ|²`); `linear_combination` checks them.
-/

namespace Malfatti.Statement

open EuclideanGeometry Real
open scoped RealInnerProductSpace

/-! ### The normal coordinates as real functions, and their identities -/

section Algebra

variable (a1 a2 b1 b2 c1 c2 l0 l1 l2 D Δ : ℝ)

/-- First normal coordinate `1 - δ₀(p) / ρ` of `p = (x, y)` (`δ₀` = distance to the line `BC`). -/
noncomputable def nfX (x y : ℝ) : ℝ :=
  1 - ((c1 - b1) * (y - b2) - (c2 - b2) * (x - b1)) * (l0 + l1 + l2) / (l0 * D)

/-- Second normal coordinate `⟪C - B, p - I⟫ / (ℓ₀ ρ)` of `p = (x, y)`; here `Δ = |D|`. -/
noncomputable def nfY (x y : ℝ) : ℝ :=
  ((c1 - b1) * (x - (l0 * a1 + l1 * b1 + l2 * c1) / (l0 + l1 + l2))
    + (c2 - b2) * (y - (l0 * a2 + l1 * b2 + l2 * c2) / (l0 + l1 + l2))) * (l0 + l1 + l2) / (l0 * Δ)

variable {a1 a2 b1 b2 c1 c2 l0 l1 l2 D Δ}

/-- Side `CA` in normal coordinates: `-cos C · X + sin C · Y = 1 - δ₁ / ρ`. -/
lemma claim₁ (x y : ℝ) (hl0 : l0 ^ 2 = (c1 - b1) ^ 2 + (c2 - b2) ^ 2)
    (h0 : l0 ≠ 0) (h1 : l1 ≠ 0) (hL : l0 + l1 + l2 ≠ 0)
    (hD : D = (b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) (hD0 : D ≠ 0) (hΔ : Δ ≠ 0) :
    (-((a1 - c1) * (b1 - c1) + (a2 - c2) * (b2 - c2)) / (l1 * l0))
        * nfX b1 b2 c1 c2 l0 l1 l2 D x y
      + (Δ / (l1 * l0)) * nfY a1 a2 b1 b2 c1 c2 l0 l1 l2 Δ x y
      = 1 - ((a1 - c1) * (y - c2) - (a2 - c2) * (x - c1)) * (l0 + l1 + l2) / (l1 * D) := by
  subst hD
  unfold nfX nfY
  field_simp
  linear_combination (-(l1 * ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) -
        (l0 + l1 + l2) * ((a1 - c1) * (y - c2) - (a2 - c2) * (x - c1)))) * hl0

/-- Side `AB` in normal coordinates: `-cos B · X - sin B · Y = 1 - δ₂ / ρ`. -/
lemma claim₂ (x y : ℝ) (hl0 : l0 ^ 2 = (c1 - b1) ^ 2 + (c2 - b2) ^ 2)
    (h0 : l0 ≠ 0) (h2 : l2 ≠ 0) (hL : l0 + l1 + l2 ≠ 0)
    (hD : D = (b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) (hD0 : D ≠ 0) (hΔ : Δ ≠ 0) :
    (-((c1 - b1) * (a1 - b1) + (c2 - b2) * (a2 - b2)) / (l0 * l2))
        * nfX b1 b2 c1 c2 l0 l1 l2 D x y
      - (Δ / (l0 * l2)) * nfY a1 a2 b1 b2 c1 c2 l0 l1 l2 Δ x y
      = 1 - ((b1 - a1) * (y - a2) - (b2 - a2) * (x - a1)) * (l0 + l1 + l2) / (l2 * D) := by
  subst hD
  unfold nfX nfY
  field_simp
  linear_combination (-(l2 * ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) -
        (l0 + l1 + l2) * ((b1 - a1) * (y - a2) - (b2 - a2) * (x - a1)))) * hl0

/-- The normal coordinates are an isometry up to the factor `ρ = Δ / L`. -/
lemma nf_isometry (x y x' y' : ℝ) (hl0 : l0 ^ 2 = (c1 - b1) ^ 2 + (c2 - b2) ^ 2)
    (h0 : l0 ≠ 0) (hL : l0 + l1 + l2 ≠ 0) (hD0 : D ≠ 0) (hΔ : Δ ≠ 0) (hΔ2 : Δ ^ 2 = D ^ 2) :
    (Δ / (l0 + l1 + l2)) ^ 2 *
      ((nfX b1 b2 c1 c2 l0 l1 l2 D x y - nfX b1 b2 c1 c2 l0 l1 l2 D x' y') ^ 2
        + (nfY a1 a2 b1 b2 c1 c2 l0 l1 l2 Δ x y - nfY a1 a2 b1 b2 c1 c2 l0 l1 l2 Δ x' y') ^ 2)
      = (x - x') ^ 2 + (y - y') ^ 2 := by
  unfold nfX nfY
  field_simp
  linear_combination ((l0 + l1 + l2) ^ 2 * ((c1 - b1) * (y - y') - (c2 - b2) * (x - x')) ^ 2) * hΔ2
    - (D ^ 2 * (l0 + l1 + l2) ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2)) * hl0

/-- If a disc of radius `r` stays `r` away from a side line (`r ℓ |D| ≤ D · cr`, with `cr` the
cross product giving the signed distance), then in normal coordinates `1 - δ / ρ + r / ρ ≤ 1`. -/
lemma side_step {r ℓ D cr L Δ : ℝ} (hℓ : 0 < ℓ) (hD : D ≠ 0) (hL : 0 < L) (hΔ : Δ = |D|)
    (h : r * ℓ * Δ ≤ D * cr) : 1 - cr * L / (ℓ * D) + r / (Δ / L) ≤ 1 := by
  have hΔpos : 0 < Δ := hΔ ▸ abs_pos.2 hD
  have hΔ2 : Δ ^ 2 = D ^ 2 := by rw [hΔ, sq_abs]
  have hD2 : 0 < D ^ 2 := by positivity
  have e1 : r / (Δ / L) = r * L * Δ / D ^ 2 := by rw [← hΔ2]; field_simp
  have e2 : cr * L / (ℓ * D) = D * cr * L / (ℓ * D ^ 2) := by field_simp
  rw [e1, e2]
  have key : r * L * Δ / D ^ 2 ≤ D * cr * L / (ℓ * D ^ 2) := by
    rw [div_le_div_iff₀ hD2 (by positivity)]
    have := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ L * D ^ 2)
    nlinarith [this]
  linarith

variable (a1 a2 b1 b2 c1 c2 l0 l1 l2 D Δ)

/-- Auxiliary quantities for the inverse of the normal coordinates. -/
noncomputable def nfα (x : ℝ) : ℝ := (1 - x) * l0 * D / (l0 + l1 + l2)

/-- Auxiliary quantities for the inverse of the normal coordinates. -/
noncomputable def nfβ (y : ℝ) : ℝ :=
  (c1 - b1) * ((l0 * a1 + l1 * b1 + l2 * c1) / (l0 + l1 + l2) - b1)
    + (c2 - b2) * ((l0 * a2 + l1 * b2 + l2 * c2) / (l0 + l1 + l2) - b2) + y * l0 * Δ / (l0 + l1 + l2)

/-- First coordinate of the point with normal coordinates `(x, y)`. -/
noncomputable def nfInv1 (x y : ℝ) : ℝ :=
  b1 + (nfβ a1 a2 b1 b2 c1 c2 l0 l1 l2 Δ y * (c1 - b1) - nfα l0 l1 l2 D x * (c2 - b2)) / l0 ^ 2

/-- Second coordinate of the point with normal coordinates `(x, y)`. -/
noncomputable def nfInv2 (x y : ℝ) : ℝ :=
  b2 + (nfβ a1 a2 b1 b2 c1 c2 l0 l1 l2 Δ y * (c2 - b2) + nfα l0 l1 l2 D x * (c1 - b1)) / l0 ^ 2

variable {a1 a2 b1 b2 c1 c2 l0 l1 l2 D Δ}

lemma nfX_inv (x y : ℝ) (hl0 : l0 ^ 2 = (c1 - b1) ^ 2 + (c2 - b2) ^ 2) (h0 : l0 ≠ 0)
    (hL : l0 + l1 + l2 ≠ 0) (hD : D ≠ 0) (_hΔ : Δ ≠ 0) :
    nfX b1 b2 c1 c2 l0 l1 l2 D (nfInv1 a1 a2 b1 b2 c1 c2 l0 l1 l2 D Δ x y)
      (nfInv2 a1 a2 b1 b2 c1 c2 l0 l1 l2 D Δ x y) = x := by
  unfold nfX nfInv1 nfInv2 nfα nfβ
  field_simp
  linear_combination (D * l0 * (1 - x)) * hl0

lemma nfY_inv (x y : ℝ) (hl0 : l0 ^ 2 = (c1 - b1) ^ 2 + (c2 - b2) ^ 2) (h0 : l0 ≠ 0)
    (hL : l0 + l1 + l2 ≠ 0) (_hD : D ≠ 0) (hΔ : Δ ≠ 0) :
    nfY a1 a2 b1 b2 c1 c2 l0 l1 l2 Δ (nfInv1 a1 a2 b1 b2 c1 c2 l0 l1 l2 D Δ x y)
      (nfInv2 a1 a2 b1 b2 c1 c2 l0 l1 l2 D Δ x y) = y := by
  unfold nfY nfInv1 nfInv2 nfα nfβ
  field_simp
  linear_combination (-Δ * l0 * y + a1 * b1 * l0 - a1 * c1 * l0 + a2 * b2 * l0 - a2 * c2 * l0
    - b1 ^ 2 * l0 - b1 ^ 2 * l2 + b1 * c1 * l0 + 2 * b1 * c1 * l2 - b2 ^ 2 * l0 - b2 ^ 2 * l2
    + b2 * c2 * l0 + 2 * b2 * c2 * l2 - c1 ^ 2 * l2 - c2 ^ 2 * l2) * hl0

/-- Converse of `side_step`: from `1 - δ / ρ + r' ≤ 1` in normal coordinates back to the side
inequality of a disc of radius `ρ r'`. -/
lemma side_step_inv {r' ℓ D cr L Δ : ℝ} (hℓ : 0 < ℓ) (hD : D ≠ 0) (hL : 0 < L) (hΔ : Δ = |D|)
    (h : 1 - cr * L / (ℓ * D) + r' ≤ 1) : Δ / L * r' * ℓ * Δ ≤ D * cr := by
  have hΔ2 : Δ ^ 2 = D ^ 2 := by rw [hΔ, sq_abs]
  have e1 : D * cr = cr * L / (ℓ * D) * (ℓ * D ^ 2 / L) := by field_simp
  have e2 : Δ / L * r' * ℓ * Δ = r' * (ℓ * D ^ 2 / L) := by
    rw [← hΔ2]; field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Algebra

/-! ### The angles of a triangle -/

section Angles

variable {A B C : Plane}

lemma not_collinear_of_affineIndependent (hABC : AffineIndependent ℝ ![A, B, C]) :
    ¬ Collinear ℝ ({A, B, C} : Set Plane) :=
  affineIndependent_iff_not_collinear_set.1 hABC

lemma angle_mem_Ioo (hABC : AffineIndependent ℝ ![A, B, C]) :
    (0 < ∠ B A C ∧ ∠ B A C < π) ∧ (0 < ∠ A B C ∧ ∠ A B C < π) ∧ (0 < ∠ A C B ∧ ∠ A C B < π) := by
  have h := not_collinear_of_affineIndependent hABC
  have hA : ¬ Collinear ℝ ({B, A, C} : Set Plane) := by
    have e : ({B, A, C} : Set Plane) = {A, B, C} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [e]
  have hC : ¬ Collinear ℝ ({A, C, B} : Set Plane) := by
    have e : ({A, C, B} : Set Plane) = {A, B, C} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [e]
  exact ⟨⟨angle_pos_of_not_collinear hA, angle_lt_pi_of_not_collinear hA⟩,
    ⟨angle_pos_of_not_collinear h, angle_lt_pi_of_not_collinear h⟩,
    ⟨angle_pos_of_not_collinear hC, angle_lt_pi_of_not_collinear hC⟩⟩

lemma angle_sum (hABC : AffineIndependent ℝ ![A, B, C]) :
    ∠ B A C + ∠ A B C + ∠ A C B = π := by
  have hBA : B ≠ A := hABC.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have h := angle_add_angle_add_angle_eq_pi C hBA
  rw [angle_comm B C A, angle_comm C A B] at h
  linarith

end Angles

/-! ### The normal form -/

/-- **Every triangle is similar to a normalised one.** For a triangle `ABC` with inradius `ρ` there
is a shape `T` whose tan-quarter coordinates are those of the angles at `A`, `B`, `C`, and a map
`f` to the plane `ℝ × ℝ` that scales distances by `1 / ρ` and sends every closed disc of radius `r`
inside `ABC` to a disc of radius `r / ρ` inside the normalised triangle of shape `T` (unit
incircle at the origin). Conversely every disc inside the normalised triangle comes from a disc
inside `ABC`. -/
theorem exists_normalForm (A B C : Plane) (hABC : AffineIndependent ℝ ![A, B, C]) :
    ∃ (T : Triangle) (ρ : ℝ) (f : Plane → ℝ × ℝ),
      0 < ρ ∧
      (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Plane).inradius = ρ ∧
      T.t = ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] ∧
      (∀ p q, ρ ^ 2 * (((f p).1 - (f q).1) ^ 2 + ((f p).2 - (f q).2) ^ 2) = dist p q ^ 2) ∧
      (∀ c r, 0 ≤ r → Metric.closedBall c r ⊆ convexHull ℝ {A, B, C} →
        (⟨(f c).1, (f c).2, r / ρ⟩ : Disc).Inside T) ∧
      (∀ x y r', 0 ≤ r' → (⟨x, y, r'⟩ : Disc).Inside T →
        ∃ c, f c = (x, y) ∧ Metric.closedBall c (ρ * r') ⊆ convexHull ℝ {A, B, C}) := by
  set s : Affine.Triangle ℝ Plane := ⟨![A, B, C], hABC⟩ with hs
  -- the triangle: twice its signed area and its sides
  set D := area2 s with hDdef
  have hDc : D = cross (B - A) (C - A) := rfl
  have hD0 : D ≠ 0 := area2_ne_zero s
  have hΔpos : 0 < |D| := abs_pos.2 hD0
  set l0 := side s 0 with hl0def
  set l1 := side s 1 with hl1def
  set l2 := side s 2 with hl2def
  have hl0c : l0 = ‖C - B‖ := rfl
  have hl1c : l1 = ‖A - C‖ := rfl
  have hl2c : l2 = ‖B - A‖ := rfl
  have hl0 : 0 < l0 := side_pos s 0
  have hl1 : 0 < l1 := side_pos s 1
  have hl2 : 0 < l2 := side_pos s 2
  have hL : 0 < l0 + l1 + l2 := by linarith
  have hl0sq : l0 ^ 2 = (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 := by rw [hl0c, norm_sub_sq]
  have hDcoord : D = (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) := by
    rw [hDc, cross, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply]
  -- the shape
  obtain ⟨⟨hA0, hAπ⟩, ⟨hB0, hBπ⟩, ⟨hC0, hCπ⟩⟩ := angle_mem_Ioo hABC
  let X : Fin 3 → ℝ := ![∠ B A C, ∠ A B C, ∠ A C B]
  have hXpos : ∀ i, 0 < X i := fun i => by fin_cases i <;> assumption
  have hXlt : ∀ i, X i < π := fun i => by fin_cases i <;> assumption
  let T := triangleOfAngles X hXpos hXlt (angle_sum hABC)
  have hT1 : T.t 1 = tanQuarter (∠ A B C) := rfl
  have hT2 : T.t 2 = tanQuarter (∠ A C B) := rfl
  -- cosines and sines of the angles at `C` and `B`
  have hcosC : cos (∠ A C B) = ((A 0 - C 0) * (B 0 - C 0) + (A 1 - C 1) * (B 1 - C 1)) / (l1 * l0) := by
    rw [cos_angle_eq, inner_eq, hl1c, hl0c, norm_sub_rev B C]
    simp only [PiLp.sub_apply]
  have hsinC : sin (∠ A C B) = |D| / (l1 * l0) := by
    have h := sin_angle_mul_eq A C B
    rw [← hl1c, norm_sub_rev B C, ← hl0c] at h
    have hc : cross (A - C) (B - C) = D := by
      rw [hDcoord]; simp only [cross, PiLp.sub_apply]; ring
    rw [hc] at h
    rw [eq_div_iff (by positivity)]
    exact h
  have hcosB : cos (∠ A B C) = ((C 0 - B 0) * (A 0 - B 0) + (C 1 - B 1) * (A 1 - B 1)) / (l0 * l2) := by
    rw [cos_angle_eq, inner_eq, hl0c, hl2c, norm_sub_rev A B]
    simp only [PiLp.sub_apply]
    ring
  have hsinB : sin (∠ A B C) = |D| / (l0 * l2) := by
    have h := sin_angle_mul_eq A B C
    rw [norm_sub_rev A B, ← hl2c, ← hl0c] at h
    have hc : |cross (A - B) (C - B)| = |D| := by
      rw [hDcoord, ← abs_neg]; congr 1; simp only [cross, PiLp.sub_apply]; ring
    rw [hc] at h
    rw [eq_div_iff (by positivity)]
    linear_combination h
  -- the normalising map
  let f : Plane → ℝ × ℝ := fun p =>
    (nfX (B 0) (B 1) (C 0) (C 1) l0 l1 l2 D (p 0) (p 1),
     nfY (A 0) (A 1) (B 0) (B 1) (C 0) (C 1) l0 l1 l2 |D| (p 0) (p 1))
  -- the three side lines in normal coordinates
  have hdot0 : ∀ p : Plane,
      dot (T.normal 0) (f p) = 1 - cross (C - B) (p - B) * (l0 + l1 + l2) / (l0 * D) := by
    intro p
    rw [Triangle.normal_zero]
    simp only [dot, f, nfX, cross, PiLp.sub_apply]
    ring
  have hdot1 : ∀ p : Plane,
      dot (T.normal 1) (f p) = 1 - cross (A - C) (p - C) * (l0 + l1 + l2) / (l1 * D) := by
    intro p
    rw [Triangle.normal_one, hT2, cos4_tanQuarter hC0 hCπ, sin4_tanQuarter hC0 hCπ, hcosC, hsinC]
    have key := claim₁ (a1 := A 0) (a2 := A 1) (b1 := B 0) (b2 := B 1) (c1 := C 0) (c2 := C 1)
      (l2 := l2) (p 0) (p 1) hl0sq hl0.ne' hl1.ne' hL.ne' hDcoord hD0 hΔpos.ne'
    simp only [dot, f, cross, PiLp.sub_apply]
    linear_combination key
  have hdot2 : ∀ p : Plane,
      dot (T.normal 2) (f p) = 1 - cross (B - A) (p - A) * (l0 + l1 + l2) / (l2 * D) := by
    intro p
    rw [Triangle.normal_two, hT1, cos4_tanQuarter hB0 hBπ, sin4_tanQuarter hB0 hBπ, hcosB, hsinB]
    have key := claim₂ (a1 := A 0) (a2 := A 1) (b1 := B 0) (b2 := B 1) (c1 := C 0) (c2 := C 1)
      (l1 := l1) (p 0) (p 1) hl0sq hl0.ne' hl2.ne' hL.ne' hDcoord hD0 hΔpos.ne'
    simp only [dot, f, cross, PiLp.sub_apply]
    linear_combination key
  have hAB : A ≠ B := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hBC : B ≠ C := hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hCA : C ≠ A := hABC.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have e1 : ({B, C, A} : Set Plane) = {A, B, C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have e2 : ({C, A, B} : Set Plane) = {A, B, C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hD1 : cross (C - B) (A - B) = D := by
    rw [hDcoord]; simp only [cross, PiLp.sub_apply]; ring
  have hD2 : cross (A - C) (B - C) = D := by
    rw [hDcoord]; simp only [cross, PiLp.sub_apply]; ring
  refine ⟨T, |D| / (l0 + l1 + l2), f, by positivity, inradius_eq s, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> rfl
  · intro p q
    rw [dist_sq_eq]
    exact nf_isometry _ _ _ _ hl0sq hl0.ne' hL.ne' hD0 hΔpos.ne' (sq_abs D)
  · intro c r hr hc
    -- the disc keeps its radius away from each side line
    have hside0 : r * l0 * |D| ≤ D * cross (C - B) (c - B) := by
      have := radius_le_of_subset hr (by rwa [← hDc]) hBC hc
      rwa [← hDc, ← hl0c] at this
    have hside1 : r * l1 * |D| ≤ D * cross (A - C) (c - C) := by
      have := radius_le_of_subset hr (by rw [hD1]; exact hD0) hCA (by rw [e1]; exact hc)
      rwa [hD1, ← hl1c] at this
    have hside2 : r * l2 * |D| ≤ D * cross (B - A) (c - A) := by
      have := radius_le_of_subset hr (by rw [hD2]; exact hD0) hAB (by rw [e2]; exact hc)
      rwa [hD2, ← hl2c] at this
    intro i
    fin_cases i
    · show dot (T.normal 0) (f c) + r / (|D| / (l0 + l1 + l2)) ≤ 1
      rw [hdot0]; exact side_step hl0 hD0 hL rfl hside0
    · show dot (T.normal 1) (f c) + r / (|D| / (l0 + l1 + l2)) ≤ 1
      rw [hdot1]; exact side_step hl1 hD0 hL rfl hside1
    · show dot (T.normal 2) (f c) + r / (|D| / (l0 + l1 + l2)) ≤ 1
      rw [hdot2]; exact side_step hl2 hD0 hL rfl hside2
  · intro x y r' hr' hin
    let c : Plane := !₂[nfInv1 (A 0) (A 1) (B 0) (B 1) (C 0) (C 1) l0 l1 l2 D |D| x y,
      nfInv2 (A 0) (A 1) (B 0) (B 1) (C 0) (C 1) l0 l1 l2 D |D| x y]
    have hfc : f c = (x, y) :=
      Prod.ext (nfX_inv x y hl0sq hl0.ne' hL.ne' hD0 hΔpos.ne')
        (nfY_inv x y hl0sq hl0.ne' hL.ne' hD0 hΔpos.ne')
    refine ⟨c, hfc, ?_⟩
    have hin' : ∀ i, dot (T.normal i) (f c) + r' ≤ 1 := by rw [hfc]; exact hin
    have s0 := side_step_inv hl0 hD0 hL rfl (by rw [← hdot0]; exact hin' 0)
    have s1 := side_step_inv hl1 hD0 hL rfl (by rw [← hdot1]; exact hin' 1)
    have s2 := side_step_inv hl2 hD0 hL rfl (by rw [← hdot2]; exact hin' 2)
    exact closedBall_subset_of_sides (by rwa [← hDc]) s0 s1 s2

end Malfatti.Statement
