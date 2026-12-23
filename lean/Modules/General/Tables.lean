import Modules.General.Checker
import Modules.General.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The accuracy of the two tables

The kernel recomputes the tables with integers in units of `2 ^ -64`: `exp (± j / 128)` by repeated multiplication, and
`arctan (exp (j / 128))` by adding the differences

  `arctan (exp (x + h)) - arctan (exp x) = arctan u`, `u = (q - 1) F / (F² + q)`, `q = exp h`, `F = exp (-x)`,

with `u - u³/3 ≤ arctan u ≤ u - u³/3 + u⁵/5`. All numbers are kept between a lower and an upper bound.
-/

namespace Malfatti.Cert

open Real

/-! ### The computation -/

/-- Evaluate `n` before it is used by `f`; the value is `f n`. -/
def force (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

lemma force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

/-- `2 ^ 64`. -/
def P : ℕ := 18446744073709551616

/-- Digits of the tables. -/
def aDigit (j : ℕ) : ℕ := Nat.mod (Nat.shiftRight ATAB (Nat.mul 24 j)) 16777216
def eDigit (j : ℕ) : ℕ := Nat.mod (Nat.shiftRight ETAB (Nat.mul 32 j)) 4294967296

/-- Powers: `lo ≤ 2 ^ 64 x ^ j ≤ hi`, where `L ≤ 2 ^ 64 x ≤ H`; `chk j lo hi` is tested for `n` values of `j`. -/
def powLoop (L H : ℕ) (chk : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n + 1, j, lo, hi => chk j lo hi &&
    force (lo * L / P) fun lo' => force (hi * H / P + 1) fun hi' => powLoop L H chk n (j + 1) lo' hi'

/-- Bounds for `exp (1 / 128)`, `exp (- 1 / 128)` and `π`. -/
def QL : ℕ := 18591423680622123788
def QH : ℕ := 18591423680622123789
def RL : ℕ := 18303190372430456779
def RH : ℕ := 18303190372430456780
def piL : ℕ := 314159265358979323846
def piH : ℕ := 314159265358979323847

/-- Angles: `Flo ≤ 2 ^ 64 exp (-j / 128) ≤ Fhi` and `Glo ≤ 2 ^ 64 arctan (exp (j / 128)) ≤ Ghi`. -/
def angLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | n + 1, j, Flo, Fhi, Glo, Ghi =>
    (Nat.beq (aDigit (2048 + j) + aDigit (2048 - j)) 12582912 &&
      Nat.ble (Ghi * 25165824 * 100000000000000000000) ((aDigit (2048 + j) + 1) * piL * P) &&
      Nat.ble (aDigit (2048 + j) * piH * P) (Glo * 25165824 * 100000000000000000000 + piH * P)) &&
    force ((QL - P) * Flo * P / (Fhi * Fhi + QH * P)) fun ulo =>
    force ((QH - P) * Fhi * P / (Flo * Flo + QL * P) + 1) fun uhi =>
    force (Flo * RL / P) fun Flo' => force (Fhi * RH / P + 1) fun Fhi' =>
    force (Glo + (ulo - (uhi ^ 3 / (3 * P ^ 2) + 1))) fun Glo' =>
    force (Ghi + (uhi + (uhi ^ 5 / (5 * P ^ 4) + 1) - ulo ^ 3 / (3 * P ^ 2))) fun Ghi' =>
      angLoop n (j + 1) Flo' Fhi' Glo' Ghi'

/-- Digit `j` of the exponential table is `V x` up to `1`, where `lo ≤ 2 ^ 64 x ≤ hi`. -/
def eChk (j lo hi : ℕ) : Bool :=
  Nat.ble (16777216 * hi) ((eDigit j + 1) * P) && Nat.ble (eDigit j * P) (16777216 * lo + P)

/-- `2 ^ 64 · π / 4` between two numbers. -/
def G0 : ℕ := P * piL / 400000000000000000000
def G1 : ℕ := P * piH / 400000000000000000000 + 1

theorem angLoop_ok : angLoop 2049 0 P P G0 G1 = true := by decide +kernel
theorem expUp_ok : powLoop QL QH (fun j => eChk (3584 + j)) 513 0 P P = true := by decide +kernel
theorem expDown_ok : powLoop RL RH (fun j => eChk (3584 - j)) 3585 0 P P = true := by decide +kernel

/-! ### Arctangent -/

lemma arctan_lower {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 3 ≤ arctan u := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u => arctan u - (u - u ^ 3 / 3)) (x ^ 4 / (1 + x ^ 2)) x := fun x => by
    refine ((hasDerivAt_arctan x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3))).congr_deriv ?_
    have : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hm : Monotone fun u => arctan u - (u - u ^ 3 / 3) :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by rw [(hd x).deriv]; positivity
  have := hm hu
  simp at this; linarith

lemma arctan_upper {u : ℝ} (hu : 0 ≤ u) : arctan u ≤ u - u ^ 3 / 3 + u ^ 5 / 5 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u => u - u ^ 3 / 3 + u ^ 5 / 5 - arctan u) (x ^ 6 / (1 + x ^ 2)) x := fun x => by
    refine ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 5 x).div_const 5)).sub
      (hasDerivAt_arctan x)).congr_deriv ?_
    have : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    field_simp; push_cast; ring
  have hm : Monotone fun u => u - u ^ 3 / 3 + u ^ 5 / 5 - arctan u :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by rw [(hd x).deriv]; positivity
  have := hm hu
  simp at this; linarith

/-- The difference of two values of `gd = arctan ∘ exp`. -/
lemma gd_add {x h : ℝ} (hh : 0 ≤ h) :
    gd (x + h) = gd x + arctan ((exp h - 1) * exp (-x) / (exp (-x) ^ 2 + exp h)) := by
  have hE := exp_pos x
  have hq := exp_pos h
  have hq1 : 1 ≤ exp h := one_le_exp hh
  have key : arctan (exp (x + h)) - arctan (exp x) = arctan ((exp h - 1) * exp (-x) / (exp (-x) ^ 2 + exp h)) := by
    have hlt : exp (x + h) * -exp x < 1 := by have := exp_pos (x + h); nlinarith
    rw [sub_eq_add_neg, ← arctan_neg, arctan_add hlt]
    congr 1
    rw [exp_add, exp_neg]
    have h0 : 0 < 1 - exp x * exp h * -exp x := by nlinarith [mul_pos (mul_pos hE hq) hE]
    rw [div_eq_div_iff h0.ne' (by positivity)]
    field_simp
    ring
  unfold gd; linarith

/-! ### Bounds for floors -/

lemma P_pos : (0 : ℝ) < P := by norm_num [P]

lemma div_le_real {a b : ℕ} : ((a / b : ℕ) : ℝ) ≤ a / b := Nat.cast_div_le

lemma real_le_div {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have := (Nat.lt_div_mul_add (a := a) hb).le
  have h : a ≤ (a / b + 1) * b := by nlinarith
  exact_mod_cast h

lemma sub_cast_le {a b : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (a : ℝ) - b ≤ x) : ((a - b : ℕ) : ℝ) ≤ x := by
  rcases le_total b a with hab | hab
  · rwa [Nat.cast_sub hab]
  · rw [Nat.sub_eq_zero_of_le hab]; simpa using hx

lemma le_sub_cast {a b : ℕ} : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]; exact_mod_cast (le_tsub_add : a ≤ a - b + b)

/-! ### `exp (± 1 / 128)` and `π` -/

lemma q_bounds : (QL : ℝ) ≤ P * exp (1 / 128) ∧ P * exp (1 / 128) ≤ QH := by
  have h := Real.exp_bound (x := 1 / 128) (by norm_num) (n := 12) (by norm_num)
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  norm_num [Finset.sum_range_succ, Nat.factorial, P, QL, QH] at h1 h2 ⊢
  constructor <;> linarith

lemma q_bounds' : (RL : ℝ) ≤ P * exp (-(1 / 128)) ∧ P * exp (-(1 / 128)) ≤ RH := by
  have h := Real.exp_bound (x := -(1 / 128)) (by norm_num) (n := 12) (by norm_num)
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  norm_num [Finset.sum_range_succ, Nat.factorial, P, RL, RH] at h1 h2 ⊢
  constructor <;> linarith

lemma pi_bounds : (piL : ℝ) ≤ 100000000000000000000 * π ∧ 100000000000000000000 * π ≤ piH := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  norm_num [piL, piH] at h1 h2 ⊢
  constructor <;> linarith

/-! ### The loops -/

/-- Enclosure of a real number between two integers, in units `2 ^ -64`. -/
def Enc (lo hi : ℕ) (x : ℝ) : Prop := (lo : ℝ) ≤ P * x ∧ P * x ≤ hi

lemma Enc.mul {lo hi L H : ℕ} {x q : ℝ} (h : Enc lo hi x) (hq : Enc L H q) (hx0 : 0 ≤ x) (hq0 : 0 ≤ q) :
    Enc (lo * L / P) (hi * H / P + 1) (x * q) := by
  have hP := P_pos
  have hP' : 0 < P := by norm_num [P]
  constructor
  · refine div_le_real.trans ?_
    rw [div_le_iff₀ hP]; push_cast
    have := mul_le_mul h.1 hq.1 (by positivity) (by positivity)
    nlinarith
  · refine le_trans ?_ (real_le_div hP')
    rw [le_div_iff₀ hP]; push_cast
    have := mul_le_mul h.2 hq.2 (by positivity) (by positivity)
    nlinarith

lemma powLoop_spec {L H : ℕ} {x : ℝ} (hq : Enc L H (exp x)) {chk : ℕ → ℕ → ℕ → Bool} :
    ∀ (n j lo hi : ℕ), Enc lo hi (exp (j * x)) → powLoop L H chk n j lo hi = true →
      ∀ i < n, ∃ lo hi, Enc lo hi (exp ((j + i : ℕ) * x)) ∧ chk (j + i) lo hi = true
  | 0, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, j, lo, hi, h, hl, i, hin => by
    simp only [powLoop, Bool.and_eq_true, force_eq] at hl
    rcases i with _ | i
    · exact ⟨lo, hi, h, hl.1⟩
    · have := powLoop_spec hq n (j + 1) _ _ (by
        have := h.mul hq (exp_pos _).le (exp_pos _).le
        rwa [← exp_add, show (j : ℝ) * x + x = ((j + 1 : ℕ) : ℝ) * x by push_cast; ring] at this) hl.2 i (by omega)
      rwa [show j + 1 + i = j + (i + 1) by omega] at this

lemma eChk_spec {j lo hi : ℕ} {x : ℝ} (h : Enc lo hi x) (hc : eChk j lo hi = true) :
    |(eDigit j : ℝ) - 16777216 * x| ≤ 1 := by
  have hP := P_pos
  simp only [eChk, Bool.and_eq_true] at hc
  have h1 : (16777216 * hi : ℝ) ≤ (eDigit j + 1) * P := by exact_mod_cast Nat.le_of_ble_eq_true hc.1
  have h2 : (eDigit j * P : ℝ) ≤ 16777216 * lo + P := by exact_mod_cast Nat.le_of_ble_eq_true hc.2
  rw [abs_le]
  constructor
  · have : 16777216 * x * P ≤ (eDigit j + 1) * P := by nlinarith [h.2]
    have := le_of_mul_le_mul_right this hP; linarith
  · have : (eDigit j : ℝ) * P ≤ (16777216 * x + 1) * P := by nlinarith [h.1]
    have := le_of_mul_le_mul_right this hP; linarith

/-- **The digits of the exponential table.** -/
theorem eDigit_spec {j : ℕ} (hj : j ≤ 4096) : |(eDigit j : ℝ) - 16777216 * exp (j / 128 - 28)| ≤ 1 := by
  have h1 : Enc P P (exp ((0 : ℕ) * (1 / 128 : ℝ))) := by simp [Enc]
  have h2 : Enc P P (exp ((0 : ℕ) * (-(1 / 128) : ℝ))) := by simp [Enc]
  rcases le_total 3584 j with h | h
  · obtain ⟨lo, hi, he, hc⟩ := powLoop_spec q_bounds 513 0 P P h1 expUp_ok (j - 3584) (by omega)
    simp only [zero_add] at he hc
    rw [show 3584 + (j - 3584) = j by omega] at hc
    have := eChk_spec he hc
    rwa [show ((j - 3584 : ℕ) : ℝ) * (1 / 128) = j / 128 - 28 by rw [Nat.cast_sub h]; push_cast; ring] at this
  · obtain ⟨lo, hi, he, hc⟩ := powLoop_spec q_bounds' 3585 0 P P h2 expDown_ok (3584 - j) (by omega)
    simp only [zero_add] at he hc
    rw [show 3584 - (3584 - j) = j by omega] at hc
    have := eChk_spec he hc
    rwa [show ((3584 - j : ℕ) : ℝ) * -(1 / 128) = j / 128 - 28 by rw [Nat.cast_sub h]; push_cast; ring] at this

/-- One step of the angle loop. -/
lemma ang_step {j Flo Fhi Glo Ghi : ℕ} (hF : Enc Flo Fhi (exp (-(j / 128)))) (hG : Enc Glo Ghi (gd (j / 128)))
    {ulo uhi : ℕ} (e1 : ulo = (QL - P) * Flo * P / (Fhi * Fhi + QH * P))
    (e2 : uhi = (QH - P) * Fhi * P / (Flo * Flo + QL * P) + 1) :
    Enc (Glo + (ulo - (uhi ^ 3 / (3 * P ^ 2) + 1))) (Ghi + (uhi + (uhi ^ 5 / (5 * P ^ 4) + 1) - ulo ^ 3 / (3 * P ^ 2)))
      (gd ((j + 1 : ℕ) / 128)) := by
  have hP := P_pos
  obtain ⟨q1, q2⟩ := q_bounds
  set q := exp (1 / 128) with hq
  set F := exp (-(j / 128) : ℝ) with hFdef
  have hF0 : 0 < F := exp_pos _
  have hq1 : 1 ≤ q := one_le_exp (by norm_num)
  obtain ⟨f1, f2⟩ := hF
  set u := (q - 1) * F / (F ^ 2 + q) with hu
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hF0.le) (by positivity)
  have hgd : gd ((j + 1 : ℕ) / 128) = gd (j / 128) + arctan u := by
    rw [show (((j + 1 : ℕ) : ℝ)) / 128 = j / 128 + 1 / 128 by push_cast; ring, gd_add (by norm_num)]
  have hQL : ((QL - P : ℕ) : ℝ) = QL - P := by rw [Nat.cast_sub (by norm_num [QL, P])]
  have hQH : ((QH - P : ℕ) : ℝ) = QH - P := by rw [Nat.cast_sub (by norm_num [QH, P])]
  have hQL0 : (0 : ℝ) ≤ QL - P := by norm_num [QL, P]
  have hQLp : (0 : ℝ) < QL := by norm_num [QL]
  have hQHp : (0 : ℝ) < QH := by norm_num [QH]
  -- bounds for `u`
  have u1 : (ulo : ℝ) ≤ P * u := by
    rw [e1]
    refine div_le_real.trans ?_
    push_cast
    rw [hQL, hu, ← mul_div_assoc, div_le_div_iff₀
      (add_pos_of_nonneg_of_pos (by positivity) (mul_pos hQHp hP)) (by positivity)]
    have a1 : ((QL : ℝ) - P) * Flo ≤ (P * (q - 1)) * (P * F) :=
      mul_le_mul (by linarith) f1 (by positivity) (mul_nonneg hP.le (by linarith))
    have a2 : P ^ 2 * (F ^ 2 + q) ≤ (Fhi : ℝ) * Fhi + QH * P := by
      have := mul_le_mul f2 f2 (by positivity) (by positivity)
      nlinarith
    calc ((QL : ℝ) - P) * Flo * P * (F ^ 2 + q) ≤ (P * (q - 1)) * (P * F) * P * (F ^ 2 + q) := by gcongr
      _ = P * ((q - 1) * F) * (P ^ 2 * (F ^ 2 + q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 (mul_nonneg hP.le (mul_nonneg (by linarith) hF0.le))
  have u2 : P * u ≤ uhi := by
    rw [e2]
    refine le_trans ?_ (real_le_div (by have : 0 < QL * P := by norm_num [QL, P]
                                        omega))
    push_cast
    rw [hQH, hu, ← mul_div_assoc, div_le_div_iff₀ (by positivity)
      (add_pos_of_nonneg_of_pos (by positivity) (mul_pos hQLp hP))]
    have a1 : (P * (q - 1)) * (P * F) ≤ ((QH : ℝ) - P) * Fhi :=
      mul_le_mul (by linarith) f2 (by positivity) (by norm_num [QH, P])
    have a2 : (Flo : ℝ) * Flo + QL * P ≤ P ^ 2 * (F ^ 2 + q) := by
      have := mul_le_mul f1 f1 (by positivity) (by positivity)
      nlinarith
    calc P * ((q - 1) * F) * ((Flo : ℝ) * Flo + QL * P) ≤ P * ((q - 1) * F) * (P ^ 2 * (F ^ 2 + q)) :=
          mul_le_mul_of_nonneg_left a2 (mul_nonneg hP.le (mul_nonneg (by linarith) hF0.le))
      _ = (P * (q - 1)) * (P * F) * P * (F ^ 2 + q) := by ring
      _ ≤ _ := by gcongr
  have c1 : P * (u ^ 3 / 3) ≤ ((uhi ^ 3 / (3 * P ^ 2) + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ (real_le_div (by norm_num [P]))
    push_cast
    rw [le_div_iff₀ (by positivity)]
    calc P * (u ^ 3 / 3) * (3 * P ^ 2) = (P * u) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) u2 3
  have c2 : ((ulo ^ 3 / (3 * P ^ 2) : ℕ) : ℝ) ≤ P * (u ^ 3 / 3) := by
    refine div_le_real.trans ?_
    push_cast
    rw [div_le_iff₀ (by positivity)]
    calc (ulo : ℝ) ^ 3 ≤ (P * u) ^ 3 := pow_le_pow_left₀ (by positivity) u1 3
      _ = _ := by ring
  have c3 : P * (u ^ 5 / 5) ≤ ((uhi ^ 5 / (5 * P ^ 4) + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ (real_le_div (by norm_num [P]))
    push_cast
    rw [le_div_iff₀ (by positivity)]
    calc P * (u ^ 5 / 5) * (5 * P ^ 4) = (P * u) ^ 5 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) u2 5
  have l1 := mul_le_mul_of_nonneg_left (arctan_lower hu0) hP.le
  have l2 := mul_le_mul_of_nonneg_left (arctan_upper hu0) hP.le
  rw [hgd]
  constructor
  · have : ((ulo - (uhi ^ 3 / (3 * P ^ 2) + 1) : ℕ) : ℝ) ≤ P * arctan u :=
      sub_cast_le (mul_nonneg hP.le (arctan_nonneg.2 hu0)) (by linarith)
    have h := hG.1
    rw [Nat.cast_add]; linarith
  · have h1 := le_sub_cast (a := uhi + (uhi ^ 5 / (5 * P ^ 4) + 1)) (b := ulo ^ 3 / (3 * P ^ 2))
    rw [Nat.cast_add uhi] at h1
    have h := hG.2
    rw [Nat.cast_add]; linarith

lemma angLoop_spec : ∀ (n j Flo Fhi Glo Ghi : ℕ), Enc Flo Fhi (exp (-(j / 128))) → Enc Glo Ghi (gd (j / 128)) →
    angLoop n j Flo Fhi Glo Ghi = true → ∀ i < n, aDigit (2048 + (j + i)) + aDigit (2048 - (j + i)) = 12582912 ∧
      |(aDigit (2048 + (j + i)) : ℝ) - 25165824 / π * gd ((j + i : ℕ) / 128)| ≤ 1
  | 0, _, _, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, j, Flo, Fhi, Glo, Ghi, hF, hG, hl, i, hin => by
    simp only [angLoop, Bool.and_eq_true, force_eq] at hl
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
    rcases i with _ | i
    · have hP := P_pos
      have hpi := pi_pos
      obtain ⟨p1, p2⟩ := pi_bounds
      have h2 : (Ghi * 25165824 * 100000000000000000000 : ℝ) ≤ (aDigit (2048 + j) + 1) * piL * P := by
        exact_mod_cast Nat.le_of_ble_eq_true h2
      have h3 : (aDigit (2048 + j) * piH * P : ℝ) ≤ Glo * 25165824 * 100000000000000000000 + piH * P := by
        exact_mod_cast Nat.le_of_ble_eq_true h3
      refine ⟨Nat.eq_of_beq_eq_true h1, ?_⟩
      simp only [add_zero]
      set a : ℝ := (aDigit (2048 + j) : ℝ) with hadef
      set g := gd (j / 128)
      have ha : 0 ≤ a := Nat.cast_nonneg _
      rw [abs_le, div_mul_eq_mul_div]
      constructor
      · have : 25165824 * g / π ≤ a + 1 := by
          rw [div_le_iff₀ hpi]
          refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < P * 100000000000000000000)
          have e1 := mul_le_mul_of_nonneg_right hG.2 (by norm_num : (0 : ℝ) ≤ 25165824 * 100000000000000000000)
          have e2 := mul_le_mul_of_nonneg_left p1 (by positivity : (0 : ℝ) ≤ (a + 1) * P)
          nlinarith
        linarith
      · have : a - 1 ≤ 25165824 * g / π := by
          rw [le_div_iff₀ hpi]
          have hg : 0 ≤ g := (arctan_pos.2 (exp_pos _)).le
          rcases le_total a 1 with h | h
          · have : (a - 1) * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hpi.le
            linarith
          · refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < P * 100000000000000000000)
            have e1 := mul_le_mul_of_nonneg_right hG.1 (by norm_num : (0 : ℝ) ≤ 25165824 * 100000000000000000000)
            have e2 := mul_le_mul_of_nonneg_left p2 (mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hP.le)
            nlinarith
        linarith
    · have h := angLoop_spec n (j + 1) _ _ _ _ (by
        have := hF.mul q_bounds' (exp_pos _).le (exp_pos _).le
        rwa [← exp_add, show -((j : ℝ) / 128) + -(1 / 128) = -(((j + 1 : ℕ) : ℝ) / 128) by push_cast; ring] at this)
        (ang_step hF hG rfl rfl) h4 i (by omega)
      rwa [show j + 1 + i = j + (i + 1) by omega] at h

/-- **The digits of the angle table.** -/
theorem aDigit_spec {j : ℕ} (hj : j ≤ 4096) : |(aDigit j : ℝ) - 25165824 / π * gd (j / 128 - 16)| ≤ 1 := by
  have hP := P_pos
  have h0 : Enc P P (exp (-((0 : ℕ) / 128 : ℝ))) := by simp [Enc]
  have h1 : Enc G0 G1 (gd ((0 : ℕ) / 128)) := by
    have e : gd (((0 : ℕ) : ℝ) / 128) = π / 4 := by simp [gd, arctan_one]
    obtain ⟨p1, p2⟩ := pi_bounds
    rw [e]
    constructor
    · refine div_le_real.trans ?_
      push_cast; rw [div_le_iff₀ (by norm_num)]; nlinarith
    · refine le_trans ?_ (real_le_div (by norm_num))
      push_cast; rw [le_div_iff₀ (by norm_num)]; nlinarith
  have key := angLoop_spec 2049 0 _ _ _ _ h0 h1 angLoop_ok
  simp only [zero_add] at key
  rcases le_total 2048 j with h | h
  · have := (key (j - 2048) (by omega)).2
    rw [show 2048 + (j - 2048) = j by omega] at this
    rwa [show ((j - 2048 : ℕ) : ℝ) / 128 = j / 128 - 16 by rw [Nat.cast_sub h]; push_cast; ring] at this
  · obtain ⟨h2, h3⟩ := key (2048 - j) (by omega)
    rw [show 2048 - (2048 - j) = j by omega] at h2
    have h2 : (aDigit (2048 + (2048 - j)) : ℝ) = 12582912 - aDigit j := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast h2
    have e : gd (((2048 - j : ℕ) : ℝ) / 128) = π / 2 - gd (j / 128 - 16) := by
      rw [← gd_neg]; congr 1; rw [Nat.cast_sub h]; push_cast; ring
    rw [h2, e] at h3
    have hpi := pi_pos.ne'
    rw [abs_le] at h3 ⊢
    have e2 : 25165824 / π * (π / 2 - gd (j / 128 - 16)) = 12582912 - 25165824 / π * gd (j / 128 - 16) := by
      field_simp; ring
    rw [e2] at h3
    constructor <;> linarith [h3.1, h3.2]

end Malfatti.Cert
