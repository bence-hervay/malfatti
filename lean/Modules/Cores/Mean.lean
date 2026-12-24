import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Basic

/-!
# Means over a cell

A shape in a cell is the mean of the three corners with weights `w`. Numbers at the corners are functions `x : Fin 3 → ℝ`, numbers at the pairs `01, 02, 12` of corners as well. The mean of the
numbers at the corners is `mix w x`, the *bump* of numbers `e` at the pairs is `∑ w_k w_l e_kl`; it is zero at the corners. All error terms come from one identity,

  `mix x * mix y = mix (x y) - bump (Δx Δy)`      (`mix_mul`).

`node_le`: a disc whose centre and radius are means reaches a node that moves with the shape, up to a bump. `mix_sq_le`: the square of its radius. `covers`: a mean is larger than a bump.
-/

namespace Malfatti

namespace Cores

/-- Weights of a mean. -/
structure IsWeight (w : Fin 3 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  sum : w 0 + w 1 + w 2 = 1

/-- The mean of numbers at the corners. -/
def mix (w x : Fin 3 → ℝ) : ℝ := w 0 * x 0 + w 1 * x 1 + w 2 * x 2

/-- The sum of `w_k w_l e_kl` for numbers `e` at the pairs `01`, `02`, `12`. -/
def bump (w e : Fin 3 → ℝ) : ℝ := w 0 * w 1 * e 0 + w 0 * w 2 * e 1 + w 1 * w 2 * e 2

/-- The products of the differences of `x` and `y` at the pairs of corners. -/
def cov (x y : Fin 3 → ℝ) : Fin 3 → ℝ := ![(x 0 - x 1) * (y 0 - y 1), (x 0 - x 2) * (y 0 - y 2), (x 1 - x 2) * (y 1 - y 2)]

@[simp] lemma cov_zero (x y : Fin 3 → ℝ) : cov x y 0 = (x 0 - x 1) * (y 0 - y 1) := rfl
@[simp] lemma cov_one (x y : Fin 3 → ℝ) : cov x y 1 = (x 0 - x 2) * (y 0 - y 2) := rfl
@[simp] lemma cov_two (x y : Fin 3 → ℝ) : cov x y 2 = (x 1 - x 2) * (y 1 - y 2) := rfl

variable {w x y e e' : Fin 3 → ℝ}

lemma mix_add (w x y : Fin 3 → ℝ) : mix w (fun k => x k + y k) = mix w x + mix w y := by unfold mix; ring
lemma mix_sub (w x y : Fin 3 → ℝ) : mix w (fun k => x k - y k) = mix w x - mix w y := by unfold mix; ring
lemma mix_smul (w x : Fin 3 → ℝ) (c : ℝ) : mix w (fun k => c * x k) = c * mix w x := by unfold mix; ring
lemma bump_add (w x y : Fin 3 → ℝ) : bump w (fun k => x k + y k) = bump w x + bump w y := by unfold bump; ring
lemma bump_sub (w x y : Fin 3 → ℝ) : bump w (fun k => x k - y k) = bump w x - bump w y := by unfold bump; ring
lemma bump_smul (w x : Fin 3 → ℝ) (c : ℝ) : bump w (fun k => c * x k) = c * bump w x := by unfold bump; ring

lemma IsWeight.mix_const (hw : IsWeight w) (c : ℝ) : mix w (fun _ => c) = c := by
  unfold mix; linear_combination c * hw.sum

lemma IsWeight.mix_le (hw : IsWeight w) (h : ∀ k, x k ≤ y k) : mix w x ≤ mix w y := by
  have := mul_le_mul_of_nonneg_left (h 0) (hw.nonneg 0)
  have := mul_le_mul_of_nonneg_left (h 1) (hw.nonneg 1)
  have := mul_le_mul_of_nonneg_left (h 2) (hw.nonneg 2)
  unfold mix; linarith

lemma IsWeight.le_mix (hw : IsWeight w) {c : ℝ} (h : ∀ k, c ≤ x k) : c ≤ mix w x := by
  rw [← hw.mix_const c]; exact hw.mix_le h

lemma IsWeight.mix_le_const (hw : IsWeight w) {c : ℝ} (h : ∀ k, x k ≤ c) : mix w x ≤ c := by
  rw [← hw.mix_const c]; exact hw.mix_le h

lemma IsWeight.mix_pos (hw : IsWeight w) (h : ∀ k, 0 < x k) : 0 < mix w x := by
  have hm : 0 < min (x 0) (min (x 1) (x 2)) := lt_min (h 0) (lt_min (h 1) (h 2))
  refine hm.trans_le (hw.le_mix fun k => ?_)
  fin_cases k
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma IsWeight.bump_le (hw : IsWeight w) (h : ∀ k, e k ≤ e' k) : bump w e ≤ bump w e' := by
  have := mul_le_mul_of_nonneg_left (h 0) (mul_nonneg (hw.nonneg 0) (hw.nonneg 1))
  have := mul_le_mul_of_nonneg_left (h 1) (mul_nonneg (hw.nonneg 0) (hw.nonneg 2))
  have := mul_le_mul_of_nonneg_left (h 2) (mul_nonneg (hw.nonneg 1) (hw.nonneg 2))
  unfold bump; linarith

lemma IsWeight.bump_nonneg (hw : IsWeight w) (h : ∀ k, 0 ≤ e k) : 0 ≤ bump w e := by
  have := hw.bump_le (e := fun _ => 0) h
  simpa [bump] using this

/-- A bump is at most a third of the largest number. -/
lemma IsWeight.bump_le_third (hw : IsWeight w) {c : ℝ} (hc : 0 ≤ c) (h : ∀ k, e k ≤ c) : bump w e ≤ c / 3 := by
  refine (hw.bump_le h).trans ?_
  have h3 : w 0 * w 1 + w 0 * w 2 + w 1 * w 2 ≤ 1 / 3 := by
    have := hw.sum
    have h2 : w 2 = 1 - w 0 - w 1 := by linarith
    rw [h2]
    nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 0 + w 1 - 2 / 3)]
  have : bump w (fun _ => c) = c * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) := by unfold bump; ring
  rw [this]
  nlinarith

/-- **The identity behind all error terms.** -/
lemma IsWeight.mix_mul (hw : IsWeight w) (x y : Fin 3 → ℝ) : mix w x * mix w y = mix w (fun k => x k * y k) - bump w (cov x y) := by
  have h2 : w 2 = 1 - w 0 - w 1 := by linarith [hw.sum]
  simp only [mix, bump, cov_zero, cov_one, cov_two, h2]; ring

lemma IsWeight.mix_sq (hw : IsWeight w) (x : Fin 3 → ℝ) : mix w x ^ 2 = mix w (fun k => x k ^ 2) - bump w (cov x x) := by
  rw [sq, hw.mix_mul]; simp only [sq]

/-- A quadratic form is at least `1` at the mean if its polar form is at least `1` for all pairs of corners. -/
lemma IsWeight.polar_le (hw : IsWeight w) {c : ℝ} (B : Fin 3 → Fin 3 → ℝ) (h : ∀ k l, c ≤ B k l) :
    c ≤ mix w fun k => mix w fun l => B k l :=
  hw.le_mix fun k => hw.le_mix fun l => h k l

/-- Discs that overlap at the corners: the means overlap, also with larger radii. -/
lemma IsWeight.overlap (hw : IsWeight w) {x y ρ : Fin 3 → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (h : ∀ k, x k ^ 2 + y k ^ 2 ≤ ρ k ^ 2) {g : ℝ} (hg : 0 ≤ g) :
    mix w x ^ 2 + mix w y ^ 2 ≤ (mix w ρ + g) ^ 2 := by
  have key : ∀ k l, x k * x l + y k * y l ≤ ρ k * ρ l := fun k l => by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (hρ k) (hρ l)) |>.2
    have h1 := mul_le_mul (h k) (h l) (by positivity) (by positivity)
    nlinarith [sq_nonneg (x k * y l - x l * y k)]
  have h1 : mix w x ^ 2 + mix w y ^ 2 ≤ mix w ρ ^ 2 := by
    have h2 : mix w x ^ 2 + mix w y ^ 2 = mix w fun k => mix w fun l => x k * x l + y k * y l := by simp only [mix]; ring
    have h3 : mix w ρ ^ 2 = mix w fun k => mix w fun l => ρ k * ρ l := by simp only [mix]; ring
    rw [h2, h3]
    exact hw.mix_le fun k => hw.mix_le fun l => key k l
  have h2 : 0 ≤ mix w ρ := hw.le_mix hρ
  nlinarith

/-- **A node that moves.** The condition for a disc to reach it is `p² A + q B + p C + D ≤ 0`; `p`, `q` are means (coordinates of the shape), `C`, `D` are means (linear in the disc), and `A`, `B` are means
minus `α`, `β` times a bump (quadratic in the disc). If the condition holds at the corners, it holds everywhere up to a bump. -/
lemma IsWeight.node_le (hw : IsWeight w) {p q A B C D σ e : Fin 3 → ℝ} {α β c m κ : ℝ}
    (h : ∀ k, p k ^ 2 * A k + q k * B k + p k * C k + D k ≤ 0)
    (hκ₀ : 0 ≤ α * mix w (fun k => p k ^ 2) + β * mix w q) (hκ : ∀ k, α * p k ^ 2 + β * q k ≤ κ)
    (hm : -m ≤ mix w A - α * bump w σ)
    (he : ∀ i, -(cov (fun k => p k ^ 2) A i + cov q B i + cov p C i) + cov p p i * m + κ * max 0 (-σ i) ≤ c * e i) :
    mix w p ^ 2 * (mix w A - α * bump w σ) + mix w q * (mix w B - β * bump w σ) + mix w p * mix w C + mix w D ≤ c * bump w e := by
  set K := α * mix w (fun k => p k ^ 2) + β * mix w q with hK
  have hKκ : K ≤ κ := by
    have : K = mix w fun k => α * p k ^ 2 + β * q k := by rw [mix_add, mix_smul, mix_smul]
    rw [this]; exact hw.mix_le_const hκ
  have hpp : ∀ i, 0 ≤ cov p p i := fun i => by fin_cases i <;> simp [mul_self_nonneg]
  have id1 := hw.mix_mul (fun k => p k ^ 2) A
  have id2 := hw.mix_mul q B
  have id3 := hw.mix_mul p C
  have id4 := hw.mix_sq p
  have hmean : mix w (fun k => p k ^ 2 * A k) + mix w (fun k => q k * B k) + mix w (fun k => p k * C k) + mix w D ≤ 0 := by
    rw [← mix_add, ← mix_add, ← mix_add]; exact hw.mix_le_const h
  have b1 : -(bump w (cov p p) * (mix w A - α * bump w σ)) ≤ bump w fun i => cov p p i * m := by
    have : bump w (fun i => cov p p i * m) = bump w (cov p p) * m := by unfold bump; ring
    rw [this]; nlinarith [hw.bump_nonneg hpp]
  have b2 : -(K * bump w σ) ≤ bump w fun i => κ * max 0 (-σ i) := by
    have : -(K * bump w σ) = bump w fun i => K * (-σ i) := by unfold bump; ring
    rw [this]
    exact hw.bump_le fun i => (mul_le_mul_of_nonneg_left (le_max_right 0 _) hκ₀).trans (mul_le_mul_of_nonneg_right hKκ (le_max_left 0 _))
  have b3 := hw.bump_le he
  have b4 : (bump w fun i => -(cov (fun k => p k ^ 2) A i + cov q B i + cov p C i) + cov p p i * m + κ * max 0 (-σ i))
      = -(bump w (cov (fun k => p k ^ 2) A) + bump w (cov q B) + bump w (cov p C)) + bump w (fun i => cov p p i * m) + bump w (fun i => κ * max 0 (-σ i)) := by
    unfold bump; ring
  have b5 : (bump w fun i => c * e i) = c * bump w e := bump_smul w e c
  rw [b4, b5] at b3
  have : mix w p ^ 2 * (mix w A - α * bump w σ) + mix w q * (mix w B - β * bump w σ) + mix w p * mix w C + mix w D
      = (mix w (fun k => p k ^ 2 * A k) + mix w (fun k => q k * B k) + mix w (fun k => p k * C k) + mix w D)
        - (bump w (cov (fun k => p k ^ 2) A) + bump w (cov q B) + bump w (cov p C))
        - bump w (cov p p) * (mix w A - α * bump w σ) - K * bump w σ := by
    rw [hK, id4]; linear_combination id1 + id2 + id3
  rw [this]; linarith

/-- The square of a radius that is a mean plus a bump. `t` is at least twice the radius plus the bump. -/
lemma IsWeight.mix_sq_le (hw : IsWeight w) {r e : Fin 3 → ℝ} {t c : ℝ} (he : ∀ i, 0 ≤ e i) (hec : ∀ i, e i ≤ c) (ht : ∀ k, 2 * r k + c / 3 ≤ t) :
    (mix w r + bump w e) ^ 2 ≤ mix w (fun k => r k ^ 2) + bump w fun i => e i * t - cov r r i := by
  have h1 := hw.mix_sq r
  have h2 := hw.bump_nonneg he
  have h3 := hw.bump_le_third ((he 0).trans (hec 0)) hec
  have h4 : 2 * mix w r + bump w e ≤ t := by
    have : mix w (fun k => 2 * r k + c / 3) = 2 * mix w r + c / 3 := by rw [mix_add, mix_smul, hw.mix_const]
    have := hw.mix_le_const (x := fun k => 2 * r k + c / 3) ht
    linarith
  have h5 : (bump w fun i => e i * t - cov r r i) = bump w e * t - bump w (cov r r) := by unfold bump; ring
  rw [h5]
  nlinarith

/-- A mean of positive numbers is larger than a bump: either every pair of numbers is large enough, or all of them are. -/
lemma IsWeight.covers (hw : IsWeight w) {s e : Fin 3 → ℝ} (hs : ∀ k, 0 < s k)
    (h : (e 0 ≤ s 0 + s 1 ∧ e 1 ≤ s 0 + s 2 ∧ e 2 ≤ s 1 + s 2) ∨ ∃ c, 0 ≤ c ∧ (∀ i, e i ≤ c) ∧ ∀ k, c < 3 * s k) : bump w e < mix w s := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨c, hc, h1, h2⟩
  · have h3 : mix w s = w 0 ^ 2 * s 0 + w 1 ^ 2 * s 1 + w 2 ^ 2 * s 2 + bump w ![s 0 + s 1, s 0 + s 2, s 1 + s 2] := by
      have : w 2 = 1 - w 0 - w 1 := by linarith [hw.sum]
      simp only [mix, bump, this, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have h4 : bump w e ≤ bump w ![s 0 + s 1, s 0 + s 2, s 1 + s 2] :=
      hw.bump_le fun i => by fin_cases i <;> simpa
    have h5 : 0 < w 0 ^ 2 * s 0 + w 1 ^ 2 * s 1 + w 2 ^ 2 * s 2 := by
      have hp : ∀ k, 0 ≤ w k ^ 2 * s k := fun k => mul_nonneg (sq_nonneg _) (hs k).le
      have : 0 < w 0 ∨ 0 < w 1 ∨ 0 < w 2 := by
        by_contra hc
        simp only [not_or, not_lt] at hc
        linarith [hw.sum, hc.1, hc.2.1, hc.2.2]
      rcases this with h | h | h
      · linarith [hp 1, hp 2, mul_pos (pow_pos h 2) (hs 0)]
      · linarith [hp 0, hp 2, mul_pos (pow_pos h 2) (hs 1)]
      · linarith [hp 0, hp 1, mul_pos (pow_pos h 2) (hs 2)]
    linarith
  · have h3 := hw.bump_le_third hc h1
    have h4 : c / 3 < mix w s := by
      have := hw.mix_pos (x := fun k => s k - c / 3) fun k => by have := h2 k; linarith
      rw [mix_sub, hw.mix_const] at this
      linarith
    linarith

end Cores

end Malfatti
