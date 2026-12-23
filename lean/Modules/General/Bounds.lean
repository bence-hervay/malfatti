import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Linear interpolation in a triangle

A point of a cell is a convex combination of its three vertices, with weights `w k`. If `f + M x² / 2` is convex, then
`f` at the convex combination of `z 0, z 1, z 2` exceeds the convex combination of the values by at most `M R² / 8`,
where `R` is the difference between the largest and the smallest of the `z k`. This is applied to `arctan ∘ exp`,
`exp` and `tan`.
-/

namespace Malfatti

open Real Finset

/-- Weights of a convex combination of three points. -/
structure Weights (w : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ w k
  sum : w 0 + w 1 + w 2 = 1

/-- The convex combination `w 0 x 0 + w 1 x 1 + w 2 x 2`. -/
def comb (w x : ℕ → ℝ) : ℝ := w 0 * x 0 + w 1 * x 1 + w 2 * x 2

section comb

variable {w x y : ℕ → ℝ}

lemma comb_add : comb w (fun k => x k + y k) = comb w x + comb w y := by unfold comb; ring
lemma comb_sub : comb w (fun k => x k - y k) = comb w x - comb w y := by unfold comb; ring
lemma comb_mul (c : ℝ) : comb w (fun k => c * x k) = c * comb w x := by unfold comb; ring
lemma Weights.comb_const (hw : Weights w) (c : ℝ) : comb w (fun _ => c) = c := by
  unfold comb; linear_combination c * hw.sum

lemma Weights.comb_le (hw : Weights w) (h : ∀ k < 3, x k ≤ y k) : comb w x ≤ comb w y := by
  unfold comb
  have h0 := mul_le_mul_of_nonneg_left (h 0 (by omega)) (hw.nonneg 0)
  have h1 := mul_le_mul_of_nonneg_left (h 1 (by omega)) (hw.nonneg 1)
  have h2 := mul_le_mul_of_nonneg_left (h 2 (by omega)) (hw.nonneg 2)
  linarith

lemma Weights.comb_le_const (hw : Weights w) {c : ℝ} (h : ∀ k < 3, x k ≤ c) : comb w x ≤ c := by
  rw [← hw.comb_const c]; exact hw.comb_le h

lemma Weights.const_le_comb (hw : Weights w) {c : ℝ} (h : ∀ k < 3, c ≤ x k) : c ≤ comb w x := by
  rw [← hw.comb_const c]; exact hw.comb_le h

lemma Weights.comb_lt_const (hw : Weights w) {c : ℝ} (h : ∀ k < 3, x k < c) : comb w x < c := by
  set m := max (x 0) (max (x 1) (x 2)) with hm
  have h1 : comb w x ≤ m := hw.comb_le_const fun k hk => by
    interval_cases k
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact h1.trans_lt (max_lt (h 0 (by omega)) (max_lt (h 1 (by omega)) (h 2 (by omega))))

lemma comb_sum {ι : Type*} (l : List ι) (f : ι → ℕ → ℝ) :
    comb w (fun k => (l.map fun i => f i k).sum) = (l.map fun i => comb w (f i)).sum := by
  induction l with
  | nil => simp [comb]
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [comb_add, ih]

/-- **Variance**: if all `x k` lie in an interval of length `R`, then `∑ w x² - (∑ w x)² ≤ R² / 4`. -/
lemma Weights.variance (hw : Weights w) {a R : ℝ} (h : ∀ k < 3, a ≤ x k ∧ x k ≤ a + R) :
    comb w (fun k => x k ^ 2) - comb w x ^ 2 ≤ R ^ 2 / 4 := by
  have h1 : 0 ≤ comb w fun k => (x k - a) * (a + R - x k) := hw.const_le_comb fun k hk =>
    mul_nonneg (sub_nonneg.2 (h k hk).1) (sub_nonneg.2 (h k hk).2)
  have h2 : (comb w fun k => (x k - a) * (a + R - x k))
      = (2 * a + R) * comb w x - comb w (fun k => x k ^ 2) - a * (a + R) := by
    unfold comb; linear_combination (-(a * (a + R))) * hw.sum
  nlinarith [sq_nonneg (comb w x - a - R / 2)]

/-- **Covariance**: `∑ w x y - (∑ w x) (∑ w y) ≤ R R' / 4`. -/
lemma Weights.covariance (hw : Weights w) {a b R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (hx : ∀ k < 3, a ≤ x k ∧ x k ≤ a + R) (hy : ∀ k < 3, b ≤ y k ∧ y k ≤ b + R') :
    comb w (fun k => x k * y k) - comb w x * comb w y ≤ R * R' / 4 := by
  -- from the variance of `R' x + R y`
  have hv := hw.variance (x := fun k => R' * x k + R * y k) (a := R' * a + R * b) (R := 2 * R * R') fun k hk => by
    have h1 := mul_le_mul_of_nonneg_left (hx k hk).1 hR'
    have h2 := mul_le_mul_of_nonneg_left (hx k hk).2 hR'
    have h3 := mul_le_mul_of_nonneg_left (hy k hk).1 hR
    have h4 := mul_le_mul_of_nonneg_left (hy k hk).2 hR
    constructor <;> nlinarith
  -- and the variance of `R' x - R y` is non-negative
  have hv' : 0 ≤ comb w (fun k => (R' * x k - R * y k) ^ 2) - comb w (fun k => R' * x k - R * y k) ^ 2 := by
    have : comb w (fun k => (R' * x k - R * y k) ^ 2) - comb w (fun k => R' * x k - R * y k) ^ 2
        = comb w (fun k => (R' * x k - R * y k - comb w fun k => R' * x k - R * y k) ^ 2) := by
      generalize hm : (comb w fun k => R' * x k - R * y k) = m
      unfold comb at hm ⊢
      linear_combination (2 * m) * hm - m ^ 2 * hw.sum
    rw [this]; exact hw.const_le_comb fun k _ => sq_nonneg _
  have e : 4 * (R * R') * (comb w (fun k => x k * y k) - comb w x * comb w y)
      = (comb w (fun k => (R' * x k + R * y k) ^ 2) - comb w (fun k => R' * x k + R * y k) ^ 2)
        - (comb w (fun k => (R' * x k - R * y k) ^ 2) - comb w (fun k => R' * x k - R * y k) ^ 2) := by
    unfold comb; ring
  rcases (mul_nonneg hR hR').eq_or_lt with h0 | h0
  · -- one of the two is constant
    rw [← h0]
    rcases mul_eq_zero.1 h0.symm with h | h
    · have hx' : ∀ k < 3, x k = a := fun k hk => le_antisymm (by have := (hx k hk).2; linarith) (hx k hk).1
      have : comb w (fun k => x k * y k) - comb w x * comb w y = 0 := by
        have h0 := hx' 0 (by omega); have h1 := hx' 1 (by omega); have h2 := hx' 2 (by omega)
        simp only [comb, h0, h1, h2]; linear_combination (-a * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2)) * hw.sum
      rw [this]; norm_num
    · have hy' : ∀ k < 3, y k = b := fun k hk => le_antisymm (by have := (hy k hk).2; linarith) (hy k hk).1
      have : comb w (fun k => x k * y k) - comb w x * comb w y = 0 := by
        have h0 := hy' 0 (by omega); have h1 := hy' 1 (by omega); have h2 := hy' 2 (by omega)
        simp only [comb, h0, h1, h2]; linear_combination (-b * (w 0 * x 0 + w 1 * x 1 + w 2 * x 2)) * hw.sum
      rw [this]; norm_num
  · refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * (R * R'))
    rw [e]; nlinarith

/-- Jensen's inequality for three points. -/
lemma Weights.jensen (hw : Weights w) {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) (hx : ∀ k < 3, x k ∈ s) :
    comb w x ∈ s ∧ f (comb w x) ≤ comb w fun k => f (x k) := by
  have hw0 : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ w i := fun i _ => hw.nonneg i
  have hw1 : ∑ i : Fin 3, w i = 1 := by rw [Fin.sum_univ_three]; exact hw.sum
  have hm : ∀ i ∈ (univ : Finset (Fin 3)), x i ∈ s := fun i _ => hx i i.2
  have h1 := hf.1.sum_mem hw0 hw1 hm
  have h2 := hf.map_sum_le hw0 hw1 hm
  simp only [Fin.sum_univ_three, smul_eq_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- **Interpolation error**, one side. -/
lemma Weights.interp (hw : Weights w) {s : Set ℝ} {f : ℝ → ℝ} {M a R : ℝ} (hM : 0 ≤ M)
    (hf : ConvexOn ℝ s fun x => f x + M / 2 * x ^ 2) (hs : ∀ k < 3, x k ∈ s) (h : ∀ k < 3, a ≤ x k ∧ x k ≤ a + R) :
    f (comb w x) ≤ comb w (fun k => f (x k)) + M * R ^ 2 / 8 := by
  have h1 := (hw.jensen hf hs).2
  have h2 := hw.variance h
  rw [comb_add, comb_mul (x := fun k => x k ^ 2)] at h1
  nlinarith

end comb

/-! ### The functions -/

/-- `arctan ∘ exp`. -/
noncomputable def gd (x : ℝ) : ℝ := arctan (exp x)

lemma gd_strictMono : StrictMono gd := arctan_strictMono.comp exp_strictMono

lemma gd_neg (x : ℝ) : gd (-x) = π / 2 - gd x := by
  rw [gd, gd, exp_neg, arctan_inv_of_pos (exp_pos x)]

lemma hasDerivAt_gd (x : ℝ) : HasDerivAt gd (exp x / (1 + exp x ^ 2)) x :=
  HasDerivAt.congr_deriv ((hasDerivAt_arctan (exp x)).comp x (Real.hasDerivAt_exp x)) (by field_simp)

lemma hasDerivAt_gd' (x : ℝ) :
    HasDerivAt (fun x => exp x / (1 + exp x ^ 2)) (exp x * (1 - exp x ^ 2) / (1 + exp x ^ 2) ^ 2) x := by
  have h1 := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun x => 1 + exp x ^ 2) (2 * exp x * exp x) x :=
    HasDerivAt.congr_deriv ((h1.fun_pow 2).const_add 1) (by simp)
  exact (h1.fun_div h2 (by positivity)).congr_deriv (by congr 1; ring)

/-- `|gd''| ≤ 1/4`, because `(1 + e²)² - 4 e (e² - 1) = (e² - 2 e - 1)²`. -/
lemma gd_second (x : ℝ) : -(1 / 4) ≤ exp x * (1 - exp x ^ 2) / (1 + exp x ^ 2) ^ 2 ∧
    exp x * (1 - exp x ^ 2) / (1 + exp x ^ 2) ^ 2 ≤ 1 / 4 := by
  set e := exp x
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (e ^ 2 - 2 * e - 1)]
  · rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (e ^ 2 + 2 * e - 1)]

/-- A function with `-M ≤ f''` becomes convex by adding `M x² / 2`. -/
lemma convexOn_add_sq {D : Set ℝ} (hD : Convex ℝ D) {f f' f'' : ℝ → ℝ} {M : ℝ} (hc : ContinuousOn f D)
    (h1 : ∀ x ∈ interior D, HasDerivAt f (f' x) x) (h2 : ∀ x ∈ interior D, HasDerivAt f' (f'' x) x)
    (h3 : ∀ x ∈ interior D, -M ≤ f'' x) : ConvexOn ℝ D fun x => f x + M / 2 * x ^ 2 := by
  have hsq : ∀ x : ℝ, HasDerivAt (fun x : ℝ => M / 2 * x ^ 2) (M * x) x := fun x => by
    exact ((hasDerivAt_pow 2 x).const_mul (M / 2)).congr_deriv (by simp; ring)
  have hlin : ∀ x : ℝ, HasDerivAt (fun x : ℝ => M * x) M x := fun x => by
    simpa using (hasDerivAt_id x).const_mul M
  refine convexOn_of_hasDerivWithinAt2_nonneg hD (hc.add (by fun_prop)) (f' := fun x => f' x + M * x)
    (f'' := fun x => f'' x + M) (fun x hx => ((h1 x hx).add (hsq x)).hasDerivWithinAt)
    (fun x hx => ((h2 x hx).add (hlin x)).hasDerivWithinAt) fun x hx => by linarith [h3 x hx]

lemma gd_convex : ConvexOn ℝ Set.univ fun x => gd x + 1 / 4 / 2 * x ^ 2 :=
  convexOn_add_sq convex_univ (fun x _ => (hasDerivAt_gd x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_gd x) (fun x _ => hasDerivAt_gd' x) fun x _ => (gd_second x).1

lemma gd_concave : ConvexOn ℝ Set.univ fun x => -gd x + 1 / 4 / 2 * x ^ 2 :=
  convexOn_add_sq convex_univ (fun x _ => (hasDerivAt_gd x).neg.continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_gd x).neg) (fun x _ => (hasDerivAt_gd' x).neg) fun x _ => by
      have := (gd_second x).2; linarith

/-- `exp` is at least its interpolation minus an error. -/
lemma exp_concave (c : ℝ) : ConvexOn ℝ (Set.Iic c) fun x => -exp x + exp c / 2 * x ^ 2 :=
  convexOn_add_sq (convex_Iic c) (by fun_prop) (fun x _ => (Real.hasDerivAt_exp x).neg)
    (fun x _ => (Real.hasDerivAt_exp x).neg) fun x hx => by
      rw [interior_Iic] at hx
      exact neg_le_neg (exp_le_exp.2 (le_of_lt hx))

/-- `cot (2 φ)` as a function of `φ`, near `φ = π / 4`. -/
noncomputable def cot2 (x : ℝ) : ℝ := cos (2 * x) / sin (2 * x)

lemma hasDerivAt_cot2 {x : ℝ} (h : sin (2 * x) ≠ 0) : HasDerivAt cot2 (-2 / sin (2 * x) ^ 2) x := by
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  refine (HasDerivAt.fun_div (h2.cos) (h2.sin) h).congr_deriv ?_
  congr 1
  linear_combination -2 * sin_sq_add_cos_sq (2 * x)

lemma hasDerivAt_cot2' {x : ℝ} (h : sin (2 * x) ≠ 0) :
    HasDerivAt (fun x => -2 / sin (2 * x) ^ 2) (8 * cos (2 * x) / sin (2 * x) ^ 3) x := by
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  refine (HasDerivAt.fun_div (hasDerivAt_const x (-2 : ℝ)) (h2.sin.fun_pow 2) (pow_ne_zero 2 h)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- `cot (2 φ)` has second derivative at most `16` for `π / 8 ≤ φ ≤ π / 4`. -/
lemma cot2_concave : ConvexOn ℝ (Set.Icc (π / 8) (π / 4)) fun x => -cot2 x + 16 / 2 * x ^ 2 := by
  have hp := pi_pos
  have hsin : ∀ x ∈ Set.Icc (π / 8) (π / 4), 0 < sin (2 * x) := fun x hx =>
    sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  refine convexOn_add_sq (convex_Icc _ _)
    (fun x hx => (hasDerivAt_cot2 (hsin x hx).ne').neg.continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_cot2 (hsin x (interior_subset hx)).ne').neg)
    (fun x hx => (hasDerivAt_cot2' (hsin x (interior_subset hx)).ne').neg) fun x hx => ?_
  have hx := interior_subset hx
  have h1 := hsin x hx
  have h2 : √2 / 2 ≤ sin (2 * x) := by
    rw [← sin_pi_div_four]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hx.2]) (by linarith [hx.1])
  have h3 : cos (2 * x) ≤ √2 / 2 := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hx.2]) (by linarith [hx.1])
  have h4 : (√2 / 2) ^ 3 = √2 / 4 := by
    have : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination √2 / 8 * this
  have h5 : (√2 / 2) ^ 3 ≤ sin (2 * x) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  refine neg_le_neg ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Logarithms of the radii of gasket discs -/

/-- `- log (tan φ)`. -/
noncomputable def lgt (x : ℝ) : ℝ := -log (tan x)

/-- `log (1 + tan φ) - log (tan φ)`. -/
noncomputable def lgs (x : ℝ) : ℝ := log (1 + tan x) - log (tan x)

section
variable {x : ℝ}

lemma trig_pos (hx : x ∈ Set.Ioc 0 (π / 4)) : 0 < sin x ∧ 0 < cos x ∧ sin x ≤ cos x ∧ 0 < tan x := by
  have hp := pi_pos
  have h1 : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
  have h2 : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h3 : sin x ≤ √2 / 2 := by
    rw [← sin_pi_div_four]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) (by linarith) hx.2
  have h4 : √2 / 2 ≤ cos x := by
    rw [← cos_pi_div_four]; exact cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith) hx.2
  exact ⟨h1, h2, h3.trans h4, tan_pos_of_pos_of_lt_pi_div_two hx.1 (by linarith [hx.2])⟩

lemma hasDerivAt_lgt (hx : x ∈ Set.Ioc 0 (π / 4)) : HasDerivAt lgt (-(1 / (sin x * cos x))) x := by
  obtain ⟨hs, hc, -, ht⟩ := trig_pos hx
  refine ((Real.hasDerivAt_tan hc.ne').log ht.ne').neg.congr_deriv ?_
  rw [tan_eq_sin_div_cos]; field_simp

lemma hasDerivAt_lgs (hx : x ∈ Set.Ioc 0 (π / 4)) : HasDerivAt lgs (-(1 / (sin x * (sin x + cos x)))) x := by
  obtain ⟨hs, hc, -, ht⟩ := trig_pos hx
  have h := Real.hasDerivAt_tan hc.ne'
  refine (((h.const_add 1).log (by positivity)).sub (h.log ht.ne')).congr_deriv ?_
  rw [tan_eq_sin_div_cos]; field_simp; ring

lemma hasDerivAt_lgt' (hx : x ∈ Set.Ioc 0 (π / 4)) : HasDerivAt (fun x => -(1 / (sin x * cos x)))
    ((cos x * cos x - sin x * sin x) / (sin x * cos x) ^ 2) x := by
  obtain ⟨hs, hc, -, -⟩ := trig_pos hx
  have h : HasDerivAt (fun x => sin x * cos x) (cos x * cos x + sin x * -sin x) x :=
    (Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_cos x)
  exact ((hasDerivAt_const x (1 : ℝ)).fun_div h (by positivity)).fun_neg.congr_deriv (by ring)

lemma hasDerivAt_lgs' (hx : x ∈ Set.Ioc 0 (π / 4)) : HasDerivAt (fun x => -(1 / (sin x * (sin x + cos x))))
    ((cos x * (sin x + cos x) + sin x * (cos x - sin x)) / (sin x * (sin x + cos x)) ^ 2) x := by
  obtain ⟨hs, hc, -, -⟩ := trig_pos hx
  have h : HasDerivAt (fun x => sin x * (sin x + cos x)) (cos x * (sin x + cos x) + sin x * (cos x + -sin x)) x :=
    (Real.hasDerivAt_sin x).fun_mul ((Real.hasDerivAt_sin x).fun_add (Real.hasDerivAt_cos x))
  exact ((hasDerivAt_const x (1 : ℝ)).fun_div h (by positivity)).fun_neg.congr_deriv (by ring)

lemma lgt_convex : ConvexOn ℝ (Set.Ioc 0 (π / 4)) lgt :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc _ _)
    (fun _ hx => (hasDerivAt_lgt hx).continuousAt.continuousWithinAt)
    (fun _ hx => (hasDerivAt_lgt (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => (hasDerivAt_lgt' (interior_subset hx)).hasDerivWithinAt) fun x hx => by
      obtain ⟨hs, hc, hsc, -⟩ := trig_pos (interior_subset hx)
      exact div_nonneg (by nlinarith) (by positivity)

lemma lgs_convex : ConvexOn ℝ (Set.Ioc 0 (π / 4)) lgs :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc _ _)
    (fun _ hx => (hasDerivAt_lgs hx).continuousAt.continuousWithinAt)
    (fun _ hx => (hasDerivAt_lgs (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => (hasDerivAt_lgs' (interior_subset hx)).hasDerivWithinAt) fun x hx => by
      obtain ⟨hs, hc, hsc, -⟩ := trig_pos (interior_subset hx)
      have : 0 ≤ sin x * (cos x - sin x) := mul_nonneg hs.le (sub_nonneg.2 hsc)
      positivity

/-- `cot 2φ = sinh (- log tan φ)`. -/
lemma cot2_eq (hx : x ∈ Set.Ioc 0 (π / 4)) : cot2 x = (exp (lgt x) - exp (-lgt x)) / 2 := by
  obtain ⟨hs, hc, -, ht⟩ := trig_pos hx
  rw [lgt, neg_neg, exp_neg, exp_log ht, cot2, sin_two_mul, cos_two_mul', tan_eq_sin_div_cos]
  field_simp

end

end Malfatti
