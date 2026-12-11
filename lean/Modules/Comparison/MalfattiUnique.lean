import Modules.Comparison.Goldberg

/-!
# Three pairwise touching corner discs are the Malfatti circles

To use a comparison like `malfattiChainArea_lt_greedyArea` (type 4.040) or Goldberg's theorem (type 3.06)
for an *arbitrary* packing with the right contact graph, one must know that the contacts force the radii.
This file does that for the Malfatti part, with no square roots and no solving.

**Theorem** (`eq_malfattiRadius_of_touch`). Let `ρ₀, ρ₁, ρ₂ ∈ [0, 1]` and suppose the corner discs
`T.cornerDisc i ρᵢ` touch pairwise (squared centre distance `= (ρᵢ + ρⱼ)²`). Then `ρᵢ = T.malfattiRadius i`.

Proof. For corner discs in corners `i`, `i + 1`, touching means `4 ρ ρ' = d²` with
`d = (1 - ρ) Tᵢ + (1 - ρ') T_{i+1} ≥ 0` (`Tₓ = 2x/(1 - x²) > 0`, Goldberg file). `d` decreases in both radii,
so two solutions cannot have `ρᵢ < ρ'ᵢ` and `ρⱼ ≤ ρ'ⱼ` (`not_lt_le`): one radius going up forces the next one
down. Going once around the triangle (three steps, an odd number) gives a contradiction unless all radii
agree. The Malfatti radii are one solution (they touch, `Modules/Comparison/Goldberg.lean`).

**Same corner** (`eq_chain_of_touch_same`): a disc in corner `i` touching the corner disc `ρ` from the corner
side (`ρ' ≤ ρ`) has radius `ρ' = tᵢ² ρ`: it is the next chain disc.
-/

namespace Malfatti

namespace MalfattiUnique

/-- Monotonicity step: with `T, T' > 0`, two touching pairs `(ρ, σ)` and `(ρ', σ')` of radii in `[0, 1]`
cannot have `ρ < ρ'` and `σ ≤ σ'`. Touching: `4ρσ = ((1 - ρ) T + (1 - σ) T')²`. -/
lemma not_lt_le {A B ρ σ ρ' σ' : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : 4 * ρ * σ = ((1 - ρ) * A + (1 - σ) * B) ^ 2)
    (h' : 4 * ρ' * σ' = ((1 - ρ') * A + (1 - σ') * B) ^ 2)
    (hσ0 : 0 ≤ σ) (hρ'0 : 0 ≤ ρ') (hρ'1 : ρ' ≤ 1) (hσ'1 : σ' ≤ 1)
    (hlt : ρ < ρ') (hle : σ ≤ σ') : False := by
  have hd' : 0 ≤ (1 - ρ') * A + (1 - σ') * B := by
    have := mul_nonneg (sub_nonneg.2 hρ'1) hA.le
    have := mul_nonneg (sub_nonneg.2 hσ'1) hB.le
    linarith
  have hdd : (1 - ρ') * A + (1 - σ') * B < (1 - ρ) * A + (1 - σ) * B := by
    have := mul_lt_mul_of_pos_right hlt hA
    have := mul_le_mul_of_nonneg_right hle hB.le
    linarith
  have hsq : ((1 - ρ') * A + (1 - σ') * B) ^ 2 < ((1 - ρ) * A + (1 - σ) * B) ^ 2 :=
    pow_lt_pow_left₀ hdd hd' (by norm_num)
  have hprod : ρ * σ ≤ ρ' * σ' := mul_le_mul hlt.le hle hσ0 hρ'0
  nlinarith

end MalfattiUnique

namespace Triangle

variable (T : Triangle)

/-- `Tᵢ = 2 tᵢ / (1 - tᵢ²) > 0` (the cotangent of half the angle `i`). -/
lemma cot_half_pos (i : Fin 3) : 0 < 2 * T.t i / (1 - T.t i ^ 2) := by
  have := T.pos i; have := T.lt_one i
  have : 0 < 1 - T.t i ^ 2 := by nlinarith
  positivity

/-- Touching corner discs in adjacent corners: `4 ρ ρ' = ((1 - ρ) Tᵢ + (1 - ρ') T_{i+1})²`. -/
lemma touch_next_iff (i : Fin 3) (ρ ρ' : ℝ) :
    ((T.cornerDisc i ρ).x - (T.cornerDisc (i + 1) ρ').x) ^ 2
      + ((T.cornerDisc i ρ).y - (T.cornerDisc (i + 1) ρ').y) ^ 2 = (ρ + ρ') ^ 2 ↔
    4 * ρ * ρ' = ((1 - ρ) * (2 * T.t i / (1 - T.t i ^ 2))
      + (1 - ρ') * (2 * T.t (i + 1) / (1 - T.t (i + 1) ^ 2))) ^ 2 := by
  rw [T.cornerDisc_dist_sq_next, T.cornerScale_mul_sin4, T.cornerScale_mul_sin4]
  constructor <;> intro h
  · have e : ((1 - ρ) * (2 * T.t i) / (1 - T.t i ^ 2) + (1 - ρ') * (2 * T.t (i + 1)) / (1 - T.t (i + 1) ^ 2))
        = (1 - ρ) * (2 * T.t i / (1 - T.t i ^ 2)) + (1 - ρ') * (2 * T.t (i + 1) / (1 - T.t (i + 1) ^ 2)) := by
      ring
    rw [e] at h; nlinarith [h]
  · have e : ((1 - ρ) * (2 * T.t i) / (1 - T.t i ^ 2) + (1 - ρ') * (2 * T.t (i + 1)) / (1 - T.t (i + 1) ^ 2))
        = (1 - ρ) * (2 * T.t i / (1 - T.t i ^ 2)) + (1 - ρ') * (2 * T.t (i + 1) / (1 - T.t (i + 1) ^ 2)) := by
      ring
    rw [e]; nlinarith [h]

/-- The Malfatti circles touch (equality in `Goldberg`'s `malfatti_noOverlap_next`). -/
lemma malfatti_touch_next (i : Fin 3) :
    4 * T.malfattiRadius i * T.malfattiRadius (i + 1)
      = ((1 - T.malfattiRadius i) * (2 * T.t i / (1 - T.t i ^ 2))
        + (1 - T.malfattiRadius (i + 1)) * (2 * T.t (i + 1) / (1 - T.t (i + 1) ^ 2))) ^ 2 := by
  have := T.pos i; have := T.pos (i + 1); have := T.pos (i + 2)
  have hd : T.cornerScale i (T.malfattiRadius i) * sin4 (T.t i)
      + T.cornerScale (i + 1) (T.malfattiRadius (i + 1)) * sin4 (T.t (i + 1)) = 2 / (1 + T.t (i + 2)) := by
    rw [malfatti_cornerScale_mul_sin4, malfatti_cornerScale_mul_sin4, fin3_add_one_add_one,
      fin3_add_one_add_two, div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * (1 + T.t i) * (1 + T.t (i + 1)) * (1 + T.t (i + 2)) ^ 2)
      * T.angle_sum_rotate i
  have hr : T.malfattiRadius i * T.malfattiRadius (i + 1) = 1 / (1 + T.t (i + 2)) ^ 2 := by
    unfold malfattiRadius malfattiRadiusOf
    rw [fin3_add_one_add_one, fin3_add_one_add_two]
    field_simp
  rw [T.cornerScale_mul_sin4, T.cornerScale_mul_sin4] at hd
  have e : (1 - T.malfattiRadius i) * (2 * T.t i / (1 - T.t i ^ 2))
        + (1 - T.malfattiRadius (i + 1)) * (2 * T.t (i + 1) / (1 - T.t (i + 1) ^ 2))
      = 2 / (1 + T.t (i + 2)) := by rw [← hd]; ring
  rw [e, mul_assoc, hr, div_pow]
  ring

end Triangle

open Triangle

/-- **Three pairwise touching corner discs are the Malfatti circles.** -/
theorem eq_malfattiRadius_of_touch (T : Triangle) (ρ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ρ i) (h1 : ∀ i, ρ i ≤ 1)
    (htouch : ∀ i, ((T.cornerDisc i (ρ i)).x - (T.cornerDisc (i + 1) (ρ (i + 1))).x) ^ 2
      + ((T.cornerDisc i (ρ i)).y - (T.cornerDisc (i + 1) (ρ (i + 1))).y) ^ 2 = (ρ i + ρ (i + 1)) ^ 2) :
    ∀ i, ρ i = T.malfattiRadius i := by
  set r := T.malfattiRadius
  have hr0 : ∀ i, 0 ≤ r i := fun i => (T.malfattiRadius_pos i).le
  have hr1 : ∀ i, r i ≤ 1 := T.malfattiRadius_le_one
  have hρ : ∀ i, 4 * ρ i * ρ (i + 1) = ((1 - ρ i) * (2 * T.t i / (1 - T.t i ^ 2))
      + (1 - ρ (i + 1)) * (2 * T.t (i + 1) / (1 - T.t (i + 1) ^ 2))) ^ 2 :=
    fun i => (T.touch_next_iff i _ _).1 (htouch i)
  have hm := T.malfatti_touch_next
  -- one step around the triangle, in both directions
  have up : ∀ i, ρ i < r i → r (i + 1) < ρ (i + 1) := fun i hlt => by
    by_contra hle; rw [not_lt] at hle
    exact MalfattiUnique.not_lt_le (T.cot_half_pos i) (T.cot_half_pos (i + 1)) (hρ i) (hm i)
      (h0 _) (hr0 _) (hr1 _) (hr1 _) hlt hle
  have down : ∀ i, r i < ρ i → ρ (i + 1) < r (i + 1) := fun i hlt => by
    by_contra hle; rw [not_lt] at hle
    exact MalfattiUnique.not_lt_le (T.cot_half_pos i) (T.cot_half_pos (i + 1)) (hm i) (hρ i)
      (hr0 _) (h0 _) (h1 _) (h1 _) hlt hle
  have h3 : ∀ i : Fin 3, i + 1 + 1 + 1 = i := fun i => by fin_cases i <;> rfl
  -- `ρ i < r i` is impossible: up, down, up returns to `i` with the opposite inequality
  have no_lt : ∀ i, ¬ ρ i < r i := fun i hlt => by
    have := up (i + 1 + 1) (down (i + 1) (up i hlt))
    rw [h3] at this; linarith
  have no_gt : ∀ i, ¬ r i < ρ i := fun i hlt => by
    have := down (i + 1 + 1) (up (i + 1) (down i hlt))
    rw [h3] at this; linarith
  intro i
  exact le_antisymm (not_lt.1 (no_gt i)) (not_lt.1 (no_lt i))

/-- **The next chain disc.** A corner disc that touches the corner disc `ρ > 0` of the same corner from
the corner side (`ρ' ≤ ρ`) has radius `tᵢ² ρ`. -/
theorem eq_chain_of_touch_same (T : Triangle) (i : Fin 3) {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ') (hle : ρ' ≤ ρ)
    (htouch : ((T.cornerDisc i ρ).x - (T.cornerDisc i ρ').x) ^ 2
      + ((T.cornerDisc i ρ).y - (T.cornerDisc i ρ').y) ^ 2 = (ρ + ρ') ^ 2) :
    ρ' = T.t i ^ 2 * ρ := by
  have hw := T.bisector_sq i
  have ht0 := T.pos i
  have ht1 := T.lt_one i
  have h1t : 0 < 1 - T.t i ^ 2 := by nlinarith
  have e : ((T.cornerDisc i ρ).x - (T.cornerDisc i ρ').x) ^ 2
      + ((T.cornerDisc i ρ).y - (T.cornerDisc i ρ').y) ^ 2
      = (ρ - ρ') ^ 2 * (1 + T.t i ^ 2) ^ 2 / (1 - T.t i ^ 2) ^ 2 := by
    have : ((T.cornerDisc i ρ).x - (T.cornerDisc i ρ').x) ^ 2
        + ((T.cornerDisc i ρ).y - (T.cornerDisc i ρ').y) ^ 2
        = (T.cornerScale i ρ - T.cornerScale i ρ') ^ 2 * (4 * cos2 (T.t i) ^ 2) := by
      rw [← hw]; simp only [cornerDisc]; ring
    rw [this]
    unfold cornerScale cos2
    field_simp
    ring
  rw [e, div_eq_iff (by positivity)] at htouch
  -- `(ρ + ρ')(1 - t²) = (ρ - ρ')(1 + t²)`, both sides `≥ 0`
  have hA : 0 ≤ (ρ + ρ') * (1 - T.t i ^ 2) := mul_nonneg (by linarith) h1t.le
  have hB : 0 ≤ (ρ - ρ') * (1 + T.t i ^ 2) := mul_nonneg (by linarith) (by positivity)
  have hsq : ((ρ + ρ') * (1 - T.t i ^ 2)) ^ 2 = ((ρ - ρ') * (1 + T.t i ^ 2)) ^ 2 := by
    linear_combination htouch.symm
  have := (pow_left_inj₀ hA hB (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  linear_combination this / 2

end Malfatti
