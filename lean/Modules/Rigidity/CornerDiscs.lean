import Modules.Rigidity.Locking
import Modules.Comparison.Goldberg

/-!
# Corner discs and the chord inequality

* `chord`: two discs inscribed in corners with coordinates `p` and `q` (radii `ρ, ρ' ≤ 1`) that do not
  overlap satisfy `4 ρ ρ' ≤ d²` with `d = (1 - ρ) 2p/(1 - p²) + (1 - ρ') 2q/(1 - q²)`; this forces
  `(ρ, ρ')` below the **chord** through `(1, q²)` and `(p², 1)`:
  `(1 - q²) ρ + (1 - p²) ρ' ≤ 1 - p² q²`. The tangency curve meets the chord exactly at these two
  points, and the difference is the concave quadratic `4(ρ - p²)(1 - ρ)(1 - q²)²(1 - pq)²`. This is
  the concrete form of the Andreatta–Bezdek–Boroński convexity lemma.
* `Triangle.eq_cornerDisc_of_touches`, `Triangle.exists_eq_cornerDisc`: a disc touching two sides is
  the corner disc of its radius.
* `Triangle.cornerDisc_dist_sq_same`: the distance of two discs in the same corner.
-/

namespace Malfatti

open Triangle Variational

/-! ### The chord inequality -/

/-- The chord inequality with abbreviations `A = 1 - q²`, `B = 1 - p²`, `C = 1 - p²q²`. -/
lemma chord_core {p q ρ ρ' A B C : ℝ} (hA : A = 1 - q ^ 2) (hB : B = 1 - p ^ 2)
    (hC : C = 1 - p ^ 2 * q ^ 2) (hp0 : 0 < p) (hq0 : 0 < q) (hA0 : 0 < A) (hB0 : 0 < B)
    (hρ1 : ρ ≤ 1) (hρ'1 : ρ' ≤ 1)
    (h : 4 * ρ * ρ' * (B * A) ^ 2 ≤ (2 * p * A * (1 - ρ) + 2 * q * B * (1 - ρ')) ^ 2) :
    A * ρ + B * ρ' ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  -- `ρ > p²`: otherwise `ρ' > 1`
  have hρp : p ^ 2 < ρ := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : A * ρ ≤ A * p ^ 2 := mul_le_mul_of_nonneg_left hle hA0.le
    have h2 : C - A * p ^ 2 = B := by rw [hA, hB, hC]; ring
    have h3 : B * 1 < B * ρ' := by linarith
    exact absurd (lt_of_mul_lt_mul_left h3 hB0.le) (not_lt.2 hρ'1)
  have hρ0 : 0 < ρ := lt_of_le_of_lt (sq_nonneg p) hρp
  have hσ0 : 0 < A * ρ + B * ρ' - C := by linarith
  -- `D` at `ρ'` and `Dc` at the chord point `ρ'_c = (C - A ρ)/B`; `D = Dc - 2 q σ`
  have hD0 : 0 ≤ 2 * p * A * (1 - ρ) + 2 * q * B * (1 - ρ') :=
    add_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hρ1))
      (mul_nonneg (by positivity) (sub_nonneg.2 hρ'1))
  have hDDc : 2 * p * A * (1 - ρ) + 2 * q * B * (1 - ρ')
      ≤ 2 * p * A * (1 - ρ) + 2 * q * (B - C + A * ρ) := by
    have : 0 ≤ 2 * q * (A * ρ + B * ρ' - C) := by positivity
    linarith
  have hDsq := pow_le_pow_left₀ hD0 hDDc 2
  -- the concave quadratic: `4 ρ (C - A ρ) B A² - Dc² = 4 (ρ - p²)(1 - ρ) A² (1 - pq)²`
  have hquad : 4 * ρ * (C - A * ρ) * B * A ^ 2 - (2 * p * A * (1 - ρ) + 2 * q * (B - C + A * ρ)) ^ 2
      = 4 * (ρ - p ^ 2) * (1 - ρ) * A ^ 2 * (1 - p * q) ^ 2 := by
    rw [hA, hB, hC]; ring
  have hq_nonneg : 0 ≤ 4 * (ρ - p ^ 2) * (1 - ρ) * A ^ 2 * (1 - p * q) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hρp.le))
      (sub_nonneg.2 hρ1)) (sq_nonneg _)) (sq_nonneg _)
  have hextra : 0 < 4 * ρ * A ^ 2 * B * (A * ρ + B * ρ' - C) := by positivity
  have hsplit : 4 * ρ * ρ' * (B * A) ^ 2
      = 4 * ρ * (C - A * ρ) * B * A ^ 2 + 4 * ρ * A ^ 2 * B * (A * ρ + B * ρ' - C) := by ring
  linarith

/-- **The chord.** If `4 ρ ρ' ≤ d²` (two corner discs that do not overlap), then `(ρ, ρ')` lies below
the line through `(1, q²)` and `(p², 1)`: `(1 - q²) ρ + (1 - p²) ρ' ≤ 1 - p² q²`. Stated with
denominators cleared: `D = d (1 - p²)(1 - q²)`. -/
lemma chord {p q ρ ρ' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hρ1 : ρ ≤ 1) (hρ'1 : ρ' ≤ 1)
    (h : 4 * ρ * ρ' * ((1 - p ^ 2) * (1 - q ^ 2)) ^ 2
      ≤ (2 * p * (1 - q ^ 2) * (1 - ρ) + 2 * q * (1 - p ^ 2) * (1 - ρ')) ^ 2) :
    (1 - q ^ 2) * ρ + (1 - p ^ 2) * ρ' ≤ 1 - p ^ 2 * q ^ 2 :=
  chord_core rfl rfl rfl hp0 hq0 (by nlinarith) (by nlinarith) hρ1 hρ'1 h

/-! ### Corner discs -/

namespace Triangle

variable (T : Triangle)

lemma dot_cornerDisc_next (i : Fin 3) (ρ : ℝ) :
    dot (T.normal (i + 1)) (T.cornerDisc i ρ).centre = 1 - ρ := by
  rw [dot_cornerDisc, T.dot_normal_self, T.dot_normal_corner, ← T.cornerScale_mul i ρ]

lemma dot_cornerDisc_prev (i : Fin 3) (ρ : ℝ) :
    dot (T.normal (i + 2)) (T.cornerDisc i ρ).centre = 1 - ρ := by
  rw [dot_cornerDisc, T.dot_normal_self, dot_comm, T.dot_normal_corner, ← T.cornerScale_mul i ρ]
  ring

/-- **A disc touching the two sides at corner `i` is the corner disc of its radius.** The two tangency
conditions are linear in the centre, and the two normals are independent
(`u_{i+1} × u_{i+2} = sin 4φᵢ > 0`). -/
lemma eq_cornerDisc_of_touches {D : Disc} (i : Fin 3) (h1 : TouchesSide T D (i + 1))
    (h2 : TouchesSide T D (i + 2)) : D = T.cornerDisc i D.r := by
  obtain ⟨x, y, r⟩ := D
  have c1 := T.dot_cornerDisc_next i r
  have c2 := T.dot_cornerDisc_prev i r
  have hx := T.cross_normal_corner i
  have hs := sin4_pos (T.pos i) (T.lt_one i)
  unfold TouchesSide at h1 h2
  simp only [dot, cross, Disc.centre] at c1 c2 h1 h2 hx
  have hX : sin4 (T.t i) * (x - (T.cornerDisc i r).x) = 0 := by
    rw [← hx]
    linear_combination (T.normal (i + 2)).2 * (h1 - c1) - (T.normal (i + 1)).2 * (h2 - c2)
  have hY : sin4 (T.t i) * (y - (T.cornerDisc i r).y) = 0 := by
    rw [← hx]
    linear_combination (T.normal (i + 1)).1 * (h2 - c2) - (T.normal (i + 2)).1 * (h1 - c1)
  have hX0 := (mul_eq_zero.1 hX).resolve_left hs.ne'
  have hY0 := (mul_eq_zero.1 hY).resolve_left hs.ne'
  simp only [cornerDisc] at hX0 hY0 ⊢
  simp only [Disc.mk.injEq]
  exact ⟨by linarith, by linarith, trivial⟩

/-- A disc touching two different sides is a corner disc. -/
lemma exists_eq_cornerDisc {D : Disc} {l l' : Fin 3} (hl : TouchesSide T D l)
    (hl' : TouchesSide T D l') (hne : l ≠ l') : ∃ i, D = T.cornerDisc i D.r := by
  fin_cases l <;> fin_cases l' <;> simp at hne
  · exact ⟨2, T.eq_cornerDisc_of_touches 2 hl hl'⟩
  · exact ⟨1, T.eq_cornerDisc_of_touches 1 hl' hl⟩
  · exact ⟨2, T.eq_cornerDisc_of_touches 2 hl' hl⟩
  · exact ⟨0, T.eq_cornerDisc_of_touches 0 hl hl'⟩
  · exact ⟨1, T.eq_cornerDisc_of_touches 1 hl hl'⟩
  · exact ⟨0, T.eq_cornerDisc_of_touches 0 hl' hl⟩

/-- Squared distance of the centres of two discs in the same corner. -/
lemma cornerDisc_dist_sq_same (i : Fin 3) (ρ ρ' : ℝ) :
    (((T.cornerDisc i ρ).x - (T.cornerDisc i ρ').x) ^ 2
      + ((T.cornerDisc i ρ).y - (T.cornerDisc i ρ').y) ^ 2) * (1 - T.t i ^ 2) ^ 2
    = (ρ - ρ') ^ 2 * (1 + T.t i ^ 2) ^ 2 := by
  have hw := T.bisector_sq i
  have ht0 := T.pos i
  have ht1 := T.lt_one i
  have h1t : 1 - T.t i ^ 2 ≠ 0 := by nlinarith
  have e : ((T.cornerDisc i ρ).x - (T.cornerDisc i ρ').x) ^ 2
      + ((T.cornerDisc i ρ).y - (T.cornerDisc i ρ').y) ^ 2
      = (T.cornerScale i ρ - T.cornerScale i ρ') ^ 2 * (4 * cos2 (T.t i) ^ 2) := by
    rw [← hw]; simp only [cornerDisc]; ring
  rw [e]
  unfold cornerScale cos2
  field_simp
  ring

end Triangle

end Malfatti
