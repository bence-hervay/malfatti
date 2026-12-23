import Modules.General.Tables
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# What the functions of the checker compute

Bounds for the interpolated tables, and for the interpolation of `arctan ∘ exp` and `exp` between the three vertices of a
cell.
-/

namespace Malfatti.Cert

open Real

/-! ### Lists and small functions -/

lemma sumOf_eq {α : Type} (f : α → ℕ) (l : List α) : sumOf f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

lemma sumOf_cast {α : Type} (f : α → ℕ) (l : List α) : ((sumOf f l : ℕ) : ℝ) = (l.map fun a => (f a : ℝ)).sum := by
  induction l with
  | nil => simp [sumOf]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← Nat.cast_add]; rfl

lemma allOf_iff {α : Type} {f : α → Bool} {l : List α} : allOf f l = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp [allOf]
  | cons a l ih =>
    rw [List.forall_mem_cons, ← ih, ← Bool.and_eq_true]; rfl

lemma all3_iff {f : ℕ → Bool} : all3 f = true ↔ ∀ k < 3, f k = true := by
  simp only [all3, Bool.and_eq_true]
  constructor
  · rintro ⟨h0, h1, h2⟩ k hk; interval_cases k <;> assumption
  · intro h; exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega)⟩

lemma ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
lemma blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := ble_iff
lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

lemma spread_spec (a : ℕ → ℕ) :
    ∃ m : ℕ, ∀ k < 3, m ≤ a k ∧ 2 * a k ≤ 2 * m + spread (a 0) (a 1) (a 2) := by
  have e : spread (a 0) (a 1) (a 2) = (a 0 - a 1 + (a 1 - a 0)) + ((a 1 - a 2 + (a 2 - a 1)) + (a 0 - a 2 + (a 2 - a 0))) :=
    rfl
  refine ⟨min (a 0) (min (a 1) (a 2)), fun k hk => ?_⟩
  rw [e]
  interval_cases k <;> omega

lemma le_max3 (a : ℕ → ℕ) : ∀ k < 3, a k ≤ max3 (a 0) (a 1) (a 2) := by
  have e : max3 (a 0) (a 1) (a 2) = a 0 + ((a 1 - a 0) + (a 2 - (a 0 + (a 1 - a 0)))) := rfl
  intro k hk
  rw [e]
  interval_cases k <;> omega

lemma lab_lt (B x k : ℕ) : lab B x k < 524288 := Nat.mod_lt _ (by norm_num)

/-! ### The tables between their nodes -/

/-- `512 W / π`: the unit of the angle table. -/
noncomputable def K : ℝ := 12884901888 / π

lemma K_pos : 0 < K := div_pos (by norm_num) pi_pos

/-- Position of a number between two nodes of the table. -/
lemma split_mod {z : ℕ} (hz : z < 2097152) : z / 512 ≤ 4095 ∧ z % 512 < 512 ∧ (z : ℝ) = 512 * (z / 512 : ℕ) + (z % 512 : ℕ) := by
  refine ⟨by omega, Nat.mod_lt _ (by norm_num), ?_⟩
  exact_mod_cast (Nat.div_add_mod z 512).symm

/-- Weights of the linear interpolation in the table. -/
lemma table_weights {d : ℕ} (hd : d < 512) :
    Weights fun k => if k = 0 then (512 - d) / 512 else if k = 1 then (d : ℝ) / 512 else 0 := by
  have : (d : ℝ) < 512 := by exact_mod_cast hd
  refine ⟨fun k => ?_, by simp; ring⟩
  split
  · linarith
  split
  · positivity
  · exact le_rfl

theorem atab_spec {z : ℕ} (hz : z < 2097152) : |(atab z : ℝ) - K * gd (z / 65536 - 16)| ≤ 8704 := by
  obtain ⟨hj, hd, e⟩ := split_mod hz
  set j := z / 512 with hjdef
  set d := z % 512 with hddef
  have ha : atab z = aDigit j * (512 - d) + aDigit (j + 1) * d := rfl
  have hd' : (d : ℝ) < 512 := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h1 := abs_le.1 (aDigit_spec (j := j) (by omega))
  have h2 := abs_le.1 (aDigit_spec (j := j + 1) (by omega))
  have hw := table_weights hd
  -- the two nodes of the table around `z`
  let x : ℕ → ℝ := fun k => if k = 1 then ((j + 1 : ℕ) : ℝ) / 128 - 16 else j / 128 - 16
  have hx : ∀ k < 3, ((j : ℝ) / 128 - 16) ≤ x k ∧ x k ≤ (j / 128 - 16) + 1 / 128 := fun k _ => by
    simp only [x]; split <;> push_cast <;> constructor <;> linarith
  have hc : comb (fun k => if k = 0 then (512 - (d : ℝ)) / 512 else if k = 1 then (d : ℝ) / 512 else 0) x
      = z / 65536 - 16 := by
    simp only [comb, x]; rw [e]; push_cast; norm_num; ring
  have u1 := hw.interp (by norm_num) gd_convex (fun _ _ => Set.mem_univ _) hx
  have u2 := hw.interp (by norm_num) gd_concave (fun _ _ => Set.mem_univ _) hx
  rw [hc] at u1 u2
  simp only [comb, x] at u1 u2
  norm_num at u1 u2
  push_cast at h1 h2
  set g1 := gd ((j : ℝ) / 128 - 16)
  set g2 := gd (((j : ℝ) + 1) / 128 - 16)
  set g := gd ((z : ℝ) / 65536 - 16)
  have hpi := pi_gt_three
  have hK : K = 512 * (25165824 / π) := by unfold K; ring
  have hk : 25165824 / π ≤ 8388608 := by rw [div_le_iff₀ pi_pos]; linarith
  have hk0 : 0 < 25165824 / π := by positivity
  set κ := 25165824 / π
  have ecast : (atab z : ℝ) = aDigit j * (512 - d) + aDigit (j + 1) * d := by
    rw [ha]; push_cast [Nat.cast_sub hd.le]; ring
  have m1 := mul_le_mul_of_nonneg_left u1 hk0.le
  have m2 := mul_le_mul_of_nonneg_left u2 hk0.le
  have c1 := mul_le_mul_of_nonneg_right h1.1 (by linarith : (0 : ℝ) ≤ 512 - d)
  have c2 := mul_le_mul_of_nonneg_right h1.2 (by linarith : (0 : ℝ) ≤ 512 - d)
  have c3 := mul_le_mul_of_nonneg_right h2.1 hd0
  have c4 := mul_le_mul_of_nonneg_right h2.2 hd0
  rw [abs_le, ecast, hK]
  constructor <;> nlinarith

/-- `y / 2 ^ 16 - 28`: the exponent at position `y` of the exponential table. -/
noncomputable def ex (y : ℕ) : ℝ := y / 65536 - 28

lemma etab_bounds {y : ℕ} (hy : y < 2097152) :
    8589934592 * exp (ex y) ≤ expU y ∧ (expL y : ℝ) ≤ 8589934592 * exp (ex y) := by
  obtain ⟨hj, hd, e⟩ := split_mod hy
  set j := y / 512 with hjdef
  set d := y % 512 with hddef
  have ha : etab y = eDigit j * (512 - d) + eDigit (j + 1) * d := rfl
  have hd' : (d : ℝ) < 512 := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h1 := abs_le.1 (eDigit_spec (j := j) (by omega))
  have h2 := abs_le.1 (eDigit_spec (j := j + 1) (by omega))
  have hw := table_weights hd
  let x : ℕ → ℝ := fun k => if k = 1 then ((j + 1 : ℕ) : ℝ) / 128 - 28 else j / 128 - 28
  have hx : ∀ k < 3, ((j : ℝ) / 128 - 28) ≤ x k ∧ x k ≤ (j / 128 - 28) + 1 / 128 := fun k _ => by
    simp only [x]; split <;> push_cast <;> constructor <;> linarith
  have hc : comb (fun k => if k = 0 then (512 - (d : ℝ)) / 512 else if k = 1 then (d : ℝ) / 512 else 0) x = ex y := by
    simp only [comb, x, ex]; rw [e]; push_cast; norm_num; ring
  have u1 := (hw.jensen convexOn_exp (x := x) fun _ _ => Set.mem_univ _).2
  have u2 := hw.interp (exp_pos _).le (exp_concave (j / 128 - 28 + 1 / 128)) (fun k hk => (hx k hk).2) hx
  rw [hc] at u1 u2
  simp only [comb, x] at u1 u2
  norm_num at u1 u2
  push_cast at h1 h2
  set g1 := exp ((j : ℝ) / 128 - 28)
  set g2 := exp (((j : ℝ) + 1) / 128 - 28)
  have ecast : (etab y : ℝ) = eDigit j * (512 - d) + eDigit (j + 1) * d := by
    rw [ha]; push_cast [Nat.cast_sub hd.le]; ring
  have c1 := mul_le_mul_of_nonneg_right h1.1 (by linarith : (0 : ℝ) ≤ 512 - d)
  have c2 := mul_le_mul_of_nonneg_right h1.2 (by linarith : (0 : ℝ) ≤ 512 - d)
  have c3 := mul_le_mul_of_nonneg_right h2.1 hd0
  have c4 := mul_le_mul_of_nonneg_right h2.2 hd0
  constructor
  · have : ((expU y : ℕ) : ℝ) = etab y + 512 := by rw [show expU y = etab y + 512 from rfl]; push_cast; ring
    rw [this, ecast]; nlinarith
  · -- the largest value in the interval is at most `2 exp (ex y)`
    have hlast : exp ((j : ℝ) / 128 - 28 + 1 / 128) ≤ 1.01 * exp (ex y) := by
      have h3 : (j : ℝ) / 128 - 28 ≤ ex y := by unfold ex; rw [e]; linarith
      have h4 : exp (1 / 128 : ℝ) ≤ 1.01 := by
        have := Real.exp_bound' (x := 1 / 128) (by norm_num) (by norm_num) (n := 2) (by norm_num)
        norm_num [Finset.sum_range_succ] at this ⊢; linarith
      rw [exp_add, mul_comm]
      exact mul_le_mul h4 (exp_le_exp.2 h3) (exp_pos _).le (by norm_num)
    have hfloor : (etab y : ℝ) / 65536 ≤ ((etab y / 65536 + 1 : ℕ) : ℝ) := by
      have := real_le_div (a := etab y) (b := 65536) (by norm_num); exact_mod_cast this
    have hE := exp_pos (ex y)
    refine sub_cast_le (by positivity) ?_
    rw [show Nat.add (Nat.div (etab y) 65536) 1024 = (etab y / 65536 + 1) + 1023 by
      change etab y / 65536 + 1024 = _; ring, Nat.cast_add (etab y / 65536 + 1)]
    have hchord : (etab y : ℝ) ≤ 8589934592 * exp (ex y) * (1 + 1.01 / 131072) + 512 := by
      rw [ecast]; nlinarith
    push_cast at hfloor ⊢
    nlinarith

/-! ### Interpolation of `exp` in a cell -/

/-- `exp` of a linear function is at least the interpolation of its values at the vertices, minus `expErr`. -/
theorem exp_interp {w : ℕ → ℝ} (hw : Weights w) {y : ℕ → ℕ} (hy : ∀ k < 3, y k < 2097152) :
    comb w (fun k => (expL (y k) : ℝ)) - expErr y ≤ 8589934592 * exp (comb w fun k => ex (y k)) := by
  obtain ⟨m, hm⟩ := spread_spec y
  set s := spread (y 0) (y 1) (y 2) with hs
  have hx : ∀ k < 3, ex m ≤ ex (y k) ∧ ex (y k) ≤ ex m + s / 131072 := fun k hk => by
    have h1 : (m : ℝ) ≤ y k := by exact_mod_cast (hm k hk).1
    have h2 : (2 * y k : ℝ) ≤ 2 * m + s := by exact_mod_cast (hm k hk).2
    unfold ex; constructor <;> linarith
  -- the largest value
  obtain ⟨c, hc, hcU⟩ : ∃ c, (∀ k < 3, ex (y k) ≤ c) ∧
      8589934592 * exp c ≤ max3 (expU (y 0)) (expU (y 1)) (expU (y 2)) := by
    have hmax := le_max3 fun k => expU (y k)
    have hb : ∀ k < 3, 8589934592 * exp (ex (y k)) ≤ max3 (expU (y 0)) (expU (y 1)) (expU (y 2)) := fun k hk =>
      (etab_bounds (hy k hk)).1.trans (by exact_mod_cast hmax k hk)
    obtain ⟨i, hi, hmi⟩ : ∃ i < 3, ∀ k < 3, ex (y k) ≤ ex (y i) := by
      obtain ⟨i, hi, h⟩ := Finset.exists_max_image (Finset.range 3) (fun k => ex (y k)) ⟨0, by simp⟩
      exact ⟨i, Finset.mem_range.1 hi, fun k hk => h k (Finset.mem_range.2 hk)⟩
    exact ⟨ex (y i), hmi, hb i hi⟩
  have h := hw.interp (exp_pos c).le (exp_concave c) hc hx
  have hL : comb w (fun k => (expL (y k) : ℝ)) ≤ 8589934592 * comb w fun k => exp (ex (y k)) := by
    rw [← comb_mul]; exact hw.comb_le fun k hk => (etab_bounds (hy k hk)).2
  have hneg : comb w (fun k => -exp (ex (y k))) = -comb w fun k => exp (ex (y k)) := by unfold comb; ring
  rw [hneg] at h
  have herr : 8589934592 * (exp c * (s / 131072) ^ 2 / 8) ≤ expErr y := by
    have h1 := real_le_div (a := max3 (expU (y 0)) (expU (y 1)) (expU (y 2)) * s ^ 2) (b := 137438953472) (by norm_num)
    refine le_trans ?_ (h1.trans (by rw [show expErr y = max3 (expU (y 0)) (expU (y 1)) (expU (y 2)) * s ^ 2
      / 137438953472 + 1 from rfl]))
    rw [le_div_iff₀ (by norm_num)]
    push_cast
    have := mul_le_mul_of_nonneg_right hcU (sq_nonneg (s : ℝ))
    nlinarith
  linarith

/-! ### Interpolation of the angles in a cell -/

/-- The real label at the vertex `k`. -/
noncomputable def val (B x k : ℕ) : ℝ := lab B x k / 65536 - 7

/-- The label as a function on the cell. -/
noncomputable def lbl (w : ℕ → ℝ) (B x : ℕ) : ℝ := comb w (val B x)

lemma diff_spec (B x : ℕ) {p : ℕ × ℕ} (hp : p.2 ≤ 2) (k : ℕ) :
    diff B x p k < 2097152 ∧ (diff B x p k : ℝ) / 65536 - 16 = p.2 * (val B p.1 k - val B x k) := by
  have h1 := lab_lt B p.1 k
  have h2 := lab_lt B x k
  have e : diff B x p k = p.2 * lab B p.1 k + 1048576 - p.2 * lab B x k := rfl
  have h3 : p.2 * lab B x k ≤ p.2 * lab B p.1 k + 1048576 := by nlinarith
  constructor
  · rw [e]; have : p.2 * lab B p.1 k ≤ 2 * lab B p.1 k := Nat.mul_le_mul_right _ hp; omega
  · rw [e, Nat.cast_sub h3]; unfold val; push_cast; ring

/-- One term of an angle sum, against the interpolation of the table values. -/
lemma angle_term {w : ℕ → ℝ} (hw : Weights w) (B x : ℕ) {p : ℕ × ℕ} (hp : p.2 ≤ 2) :
    |K * gd (p.2 * (lbl w B p.1 - lbl w B x)) - comb w fun k => (atab (diff B x p k) : ℝ)|
      ≤ 8704 + 512 * ((spreadSq B x p : ℕ) / 68628) := by
  obtain ⟨m, hm⟩ := spread_spec (diff B x p)
  set s := spread (diff B x p 0) (diff B x p 1) (diff B x p 2) with hs
  have hsq : ((spreadSq B x p : ℕ) : ℝ) = (s : ℝ) ^ 2 := by
    rw [show spreadSq B x p = s ^ 2 from rfl]; push_cast; ring
  let z : ℕ → ℝ := fun k => (diff B x p k : ℝ) / 65536 - 16
  have hz : comb w z = p.2 * (lbl w B p.1 - lbl w B x) := by
    simp only [z, (diff_spec B x hp _).2, lbl]; rw [comb_mul, comb_sub]
  have hx : ∀ k < 3, (m : ℝ) / 65536 - 16 ≤ z k ∧ z k ≤ (m / 65536 - 16) + s / 131072 := fun k hk => by
    have h1 : (m : ℝ) ≤ diff B x p k := by exact_mod_cast (hm k hk).1
    have h2 : (2 * diff B x p k : ℝ) ≤ 2 * m + s := by exact_mod_cast (hm k hk).2
    simp only [z]; constructor <;> linarith
  have u1 := hw.interp (by norm_num) gd_convex (fun _ _ => Set.mem_univ _) hx
  have u2 := hw.interp (by norm_num) gd_concave (fun _ _ => Set.mem_univ _) hx
  have hneg : comb w (fun k => -gd (z k)) = -comb w fun k => gd (z k) := by unfold comb; ring
  rw [hneg] at u2
  have t1 : comb w (fun k => (atab (diff B x p k) : ℝ)) ≤ K * comb w (fun k => gd (z k)) + 8704 := by
    rw [← comb_mul, ← hw.comb_const 8704, ← comb_add]
    exact hw.comb_le fun k _ => by have := (abs_le.1 (atab_spec (diff_spec B x hp k).1)).2; linarith
  have t2 : K * comb w (fun k => gd (z k)) - 8704 ≤ comb w (fun k => (atab (diff B x p k) : ℝ)) := by
    rw [← comb_mul, ← hw.comb_const 8704, ← comb_sub]
    exact hw.comb_le fun k _ => by have := (abs_le.1 (atab_spec (diff_spec B x hp k).1)).1; linarith
  have hKe : K * (1 / 4 * ((s : ℝ) / 131072) ^ 2 / 8) ≤ 512 * ((s : ℝ) ^ 2 / 68628) := by
    have hK : K ≤ 512 * 32 * 17179869184 / 68628 := by
      unfold K; rw [div_le_iff₀ pi_pos]; have := pi_gt_d6; norm_num at this ⊢; linarith
    have := mul_le_mul_of_nonneg_right hK (sq_nonneg (s : ℝ))
    nlinarith
  have k1 := mul_le_mul_of_nonneg_left u1 K_pos.le
  have k2 := mul_le_mul_of_nonneg_left u2 K_pos.le
  rw [hz] at k1 k2
  rw [hsq, abs_le]
  constructor <;> nlinarith

end Malfatti.Cert
