import Modules.General.MaxPrinciple
import Modules.General.Reduction

/-!
# A checked cell

`cell_sound`: if `cellOk` accepts a cell, then for every triangle with shape in this cell the solution of the equations
of the graph has less area than the gasket discs named in the certificate.
-/

namespace Malfatti.Cert

open Real

/-- The triangle with angles `φ` lies in the cell with vertices `q 0`, `q 1`, `q 2`, with weights `w`. -/
structure InCell (q : ℕ → ℕ → ℕ) (w : ℕ → ℝ) (φ : Fin 3 → ℝ) : Prop where
  weights : Weights w
  angle : ∀ X < 3, 25165824 / π * ang3 φ X = comb w fun k => (q k X : ℝ)
  /-- The cell lies in the triangle of all shapes. -/
  le : ∀ k < 3, ∀ X < 3, q k X ≤ 6291456
  ge : ∀ k < 3, ∀ X < 2, 3145728 ≤ q k X
  pos : ∀ X < 3, 0 < ang3 φ X
  lt : ∀ X < 3, ang3 φ X < π / 4

/-- The angle `φ_X` at the vertex `k`. -/
noncomputable def vert (q : ℕ → ℕ → ℕ) (X k : ℕ) : ℝ := π / 25165824 * q k X

variable {q : ℕ → ℕ → ℕ} {w : ℕ → ℝ} {φ : Fin 3 → ℝ}

lemma InCell.ang_eq (h : InCell q w φ) {X : ℕ} (hX : X < 3) : ang3 φ X = comb w (vert q X) := by
  have h1 := h.angle X hX
  have hp := pi_pos.ne'
  change _ = comb w fun k => π / 25165824 * q k X
  rw [comb_mul, ← h1]; field_simp

lemma InCell.vert_le (h : InCell q w φ) {X k : ℕ} (hX : X < 3) (hk : k < 3) : vert q X k ≤ π / 4 := by
  have h1 : (q k X : ℝ) ≤ 6291456 := by exact_mod_cast h.le k hk X hX
  have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ π / 25165824)
  unfold vert; linarith

lemma InCell.vert_ge (h : InCell q w φ) {X k : ℕ} (hX : X < 2) (hk : k < 3) : π / 8 ≤ vert q X k := by
  have h1 : (3145728 : ℝ) ≤ q k X := by exact_mod_cast h.ge k hk X hX
  have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ π / 25165824)
  unfold vert; linarith

lemma K_vert (X k : ℕ) : K * vert q X k = 512 * q k X := by
  unfold K vert; have := pi_pos.ne'; field_simp; ring

/-! ### Angle sums -/

/-- The angle sum of the interpolated labels is close to the interpolation of the computed angle sums. -/
lemma angleSum_near (h : InCell q w φ) (B : ℕ) {nd : ℕ × List (ℕ × ℕ) × List ℕ} (hp : ∀ p ∈ nd.2.1, p.2 ≤ 2)
    (hX : ∀ X ∈ nd.2.2, X < 3) :
    |K * angleSum φ (lbl w B) nd - comb w fun k => (angles (q k) B k nd : ℝ)| ≤ anglesErr B nd := by
  obtain ⟨x, ps, Xs⟩ := nd
  simp only at hp hX
  -- the corners
  have h2 : K * (Xs.map fun X => 2 * ang3 φ X).sum = comb w fun k => 1024 * ((sumOf (q k) Xs : ℕ) : ℝ) := by
    rw [comb_mul]; simp only [sumOf_cast]; rw [comb_sum]
    induction Xs with
    | nil => simp
    | cons X Xs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ih fun Y hY => hX Y (List.mem_cons_of_mem _ hY), h.ang_eq (hX X (by simp))]
      congr 1
      rw [← mul_assoc, ← comb_mul, ← comb_mul]
      congr 1; funext k
      have := K_vert (q := q) X k
      linear_combination 2 * this
  -- the neighbours
  have h1 : |K * (ps.map fun p => arctan (exp (p.2 * (lbl w B p.1 - lbl w B x)))).sum
      - comb w fun k => ((sumOf (fun p => atab (diff B x p k)) ps : ℕ) : ℝ)|
      ≤ 8704 * ps.length + 512 / 68628 * ((sumOf (spreadSq B x) ps : ℕ) : ℝ) := by
    simp only [sumOf_cast]; rw [comb_sum]
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have i1 := ih fun p hq => hp p (List.mem_cons_of_mem _ hq)
      have i2 := angle_term h.weights B x (hp p (by simp))
      simp only [List.map_cons, List.sum_cons, mul_add, List.length_cons]
      push_cast
      unfold gd at i2
      rw [abs_le] at i1 i2 ⊢
      constructor <;> linarith [i1.1, i1.2, i2.1, i2.2]
  have herr : 8704 * (ps.length : ℝ) + 512 / 68628 * ((sumOf (spreadSq B x) ps : ℕ) : ℝ) ≤ anglesErr B (x, ps, Xs) := by
    have e1 : sumOf (fun _ : ℕ × ℕ => 17) ps = 17 * ps.length := by rw [sumOf_eq]; simp [mul_comm]
    have e2 : anglesErr B (x, ps, Xs) = 512 * (17 * ps.length + (sumOf (spreadSq B x) ps / 68628 + 1)) := by
      rw [← e1]; rfl
    have := real_le_div (a := sumOf (spreadSq B x) ps) (b := 68628) (by norm_num)
    rw [e2]; push_cast at this ⊢; linarith
  have e : (comb w fun k => (angles (q k) B k (x, ps, Xs) : ℝ))
      = (comb w fun k => ((sumOf (fun p => atab (diff B x p k)) ps : ℕ) : ℝ))
        + comb w fun k => 1024 * ((sumOf (q k) Xs : ℕ) : ℝ) := by
    rw [← comb_add]; congr 1; funext k
    rw [show angles (q k) B k (x, ps, Xs) = sumOf (fun p => atab (diff B x p k)) ps + 1024 * sumOf (q k) Xs from rfl]
    push_cast; ring
  rw [e, angleSum, mul_add, h2, add_sub_add_right_eq_sub]
  exact h1.trans herr

lemma K_pi : K * π = 12884901888 := by unfold K; have := pi_pos.ne'; field_simp

lemma nodeSup_sound (h : InCell q w φ) {B : ℕ} {nd : ℕ × List (ℕ × ℕ) × List ℕ} (hp : ∀ p ∈ nd.2.1, p.2 ≤ 2)
    (hX : ∀ X ∈ nd.2.2, X < 3) (hc : nodeSup q B nd = true) : angleSum φ (lbl w B) nd < π := by
  have h1 := (abs_le.1 (angleSum_near h B hp hX)).2
  have h2 : (comb w fun k => (angles (q k) B k nd : ℝ)) < 12884901888 - anglesErr B nd :=
    h.weights.comb_lt_const fun k hk => by
      have : ((angles (q k) B k nd + anglesErr B nd : ℕ) : ℝ) < 12884901888 := by
        exact_mod_cast blt_iff.1 (all3_iff.1 hc k hk)
      push_cast at this; linarith
  refine lt_of_mul_lt_mul_left ?_ K_pos.le
  rw [K_pi]; linarith

lemma nodeSub_sound (h : InCell q w φ) {B : ℕ} {nd : ℕ × List (ℕ × ℕ) × List ℕ} (hp : ∀ p ∈ nd.2.1, p.2 ≤ 2)
    (hX : ∀ X ∈ nd.2.2, X < 3) (hc : nodeSub q B nd = true) : π < angleSum φ (lbl w B) nd := by
  have h1 := (abs_le.1 (angleSum_near h B hp hX)).1
  have h2 : (comb w fun k => -(angles (q k) B k nd : ℝ)) < -12884901888 - anglesErr B nd :=
    h.weights.comb_lt_const fun k hk => by
      have : ((12884901888 + anglesErr B nd : ℕ) : ℝ) < angles (q k) B k nd := by
        exact_mod_cast blt_iff.1 (all3_iff.1 hc k hk)
      push_cast at this; linarith
  have h3 : (comb w fun k => -(angles (q k) B k nd : ℝ)) = -comb w fun k => (angles (q k) B k nd : ℝ) := by
    unfold comb; ring
  refine lt_of_mul_lt_mul_left ?_ K_pos.le
  rw [K_pi]; linarith

/-! ### Logarithms at the corners -/

lemma gd_le_iff {x y : ℝ} (hy : y ∈ Set.Ioc 0 (π / 4)) : gd x ≤ y ↔ lgt y ≤ -x := by
  have hp := pi_pos
  have ht := (trig_pos hy).2.2.2
  rw [gd, lgt, ← arctan_tan (x := y) (by linarith [hy.1]) (by linarith [hy.2]), arctan_strictMono.le_iff_le,
    arctan_tan (by linarith [hy.1]) (by linarith [hy.2]), neg_le_neg_iff, le_log_iff_exp_le ht]

lemma le_gd_iff {x y : ℝ} (hy : y ∈ Set.Ioc 0 (π / 4)) : y ≤ gd x ↔ -x ≤ lgt y := by
  have hp := pi_pos
  have ht := (trig_pos hy).2.2.2
  rw [gd, lgt, ← arctan_tan (x := y) (by linarith [hy.1]) (by linarith [hy.2]), arctan_strictMono.le_iff_le,
    arctan_tan (by linarith [hy.1]) (by linarith [hy.2]), neg_le_neg_iff, log_le_iff_le_exp ht]

/-- An upper bound for `- log (tan φ_X)` at a vertex; the vertex is not degenerate. -/
lemma lamHi_sound (h : InCell q w φ) {lam X k : ℕ} (hX : X < 3) (hk : k < 3) (hc : lamHi q lam X k = true) :
    vert q X k ∈ Set.Ioc 0 (π / 4) ∧ lgt (vert q X k) ≤ lab lam X k / 65536 := by
  have hl := lab_lt lam X k
  have h1 : ((atab (1048576 - lab lam X k) + 8704 : ℕ) : ℝ) ≤ (512 * q k X : ℕ) := by exact_mod_cast ble_iff.1 hc
  have h2 := (abs_le.1 (atab_spec (z := 1048576 - lab lam X k) (by omega))).1
  push_cast [Nat.cast_sub (show lab lam X k ≤ 1048576 by omega)] at h1 h2
  rw [show ((1048576 : ℝ) - lab lam X k) / 65536 - 16 = -(lab lam X k / 65536) by ring] at h2
  have h3 : gd (-(lab lam X k / 65536)) ≤ vert q X k := by
    refine le_of_mul_le_mul_left ?_ K_pos
    rw [K_vert]; linarith
  have hpos : 0 < vert q X k := (arctan_pos.2 (exp_pos _)).trans_le h3
  refine ⟨⟨hpos, h.vert_le hX hk⟩, ?_⟩
  simpa using (gd_le_iff ⟨hpos, h.vert_le hX hk⟩).1 h3

/-- The lower bound for `- log (tan φ_X)` at a vertex. -/
lemma lamLo_sound {lam X k : ℕ} (hv : vert q X k ∈ Set.Ioc 0 (π / 4)) (hc : lamLo q lam X k = true) :
    lab lam X k ≤ 262143 ∧ ((lab lam X k - 3 : ℕ) : ℝ) / 65536 ≤ lgt (vert q X k) := by
  have hl := lab_lt lam X k
  simp only [lamLo, Bool.and_eq_true, Bool.or_eq_true] at hc
  refine ⟨ble_iff.1 hc.1, ?_⟩
  rcases hc.2 with hc | hc
  · rw [Nat.sub_eq_zero_of_le (ble_iff.1 hc)]
    have := (le_gd_iff (x := 0) hv).1 (by rw [gd, exp_zero, arctan_one]; exact hv.2)
    simpa using this
  · have h1 : ((512 * q k X + 8704 : ℕ) : ℝ) ≤ atab (1048576 - (lab lam X k - 3)) := by exact_mod_cast ble_iff.1 hc
    have h2 := (abs_le.1 (atab_spec (z := 1048576 - (lab lam X k - 3)) (by omega))).2
    set m := lab lam X k - 3
    push_cast [Nat.cast_sub (show m ≤ 1048576 by omega)] at h1 h2
    rw [show ((1048576 : ℝ) - m) / 65536 - 16 = -(m / 65536) by ring] at h2
    have h3 : vert q X k ≤ gd (-(m / 65536)) := by
      refine le_of_mul_le_mul_left ?_ K_pos
      rw [K_vert]; linarith
    simpa using (le_gd_iff hv).1 h3

lemma ex_add (m : ℕ) : ex (1835008 + m) = m / 65536 := by unfold ex; push_cast; ring
lemma ex_sub {m : ℕ} (h : m ≤ 1835008) : ex (1835008 - m) = -(m / 65536) := by
  unfold ex; rw [Nat.cast_sub h]; push_cast; ring

/-- An upper bound for `log (1 + tan φ_X)` at a vertex. -/
lemma gOk_sound {lam g X k : ℕ} (hv : vert q X k ∈ Set.Ioc 0 (π / 4)) (h1 : lamLo q lam X k = true)
    (hc : gOk lam g X k = true) : log (1 + tan (vert q X k)) ≤ lab g X k / 65536 := by
  obtain ⟨hl, h1⟩ := lamLo_sound hv h1
  have ht := (trig_pos hv).2.2.2
  simp only [gOk, Bool.and_eq_true] at hc
  have hg := ble_iff.1 hc.1
  have h2 : ((8589934592 + expU (1835008 - (lab lam X k - 3)) : ℕ) : ℝ) ≤ expL (1835008 + lab g X k) := by
    exact_mod_cast ble_iff.1 hc.2
  have h3 := (etab_bounds (y := 1835008 - (lab lam X k - 3)) (by omega)).1
  have h4 := (etab_bounds (y := 1835008 + lab g X k) (by omega)).2
  rw [ex_sub (by omega)] at h3
  rw [ex_add] at h4
  push_cast at h2
  have h5 : tan (vert q X k) ≤ exp (-(((lab lam X k - 3 : ℕ) : ℝ) / 65536)) := by
    rw [← log_le_iff_le_exp ht]; unfold lgt at h1; linarith
  rw [log_le_iff_le_exp (by linarith)]
  linarith

/-! ### Area -/

attribute [local irreducible] expL expU expErr spread max3

/-- The name of the gasket disc number `c`. -/
def codeLabel (c : ℕ) : ExplicitLabel :=
  if c = 0 then .incircle
  else if codeKind c = 0 then .chain ⟨codeCorner c, Nat.mod_lt _ (by norm_num)⟩ ((c - 1) / 9)
  else .side ⟨codeCorner c, Nat.mod_lt _ (by norm_num)⟩ (codeKind c == 2) ((c - 1) / 9)

lemma codeLabel_injective : Function.Injective codeLabel := by
  intro a b h
  have ha : codeCorner a = (a - 1) % 3 := rfl
  have hb : codeCorner b = (b - 1) % 3 := rfl
  have ka : codeKind a = (a - 1) / 3 % 3 := rfl
  have kb : codeKind b = (b - 1) / 3 % 3 := rfl
  unfold codeLabel at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 <;>
    simp only [ExplicitLabel.chain.injEq, ExplicitLabel.side.injEq] at h
  · omega
  · have h9 := Fin.mk.inj_iff.1 h.1
    omega
  · have h9 := Fin.mk.inj_iff.1 h.1
    have h8 : (codeKind a = 2) ↔ (codeKind b = 2) := by simpa using congrArg (· = true) h.2.1
    omega

lemma nodup_of_decreasing : ∀ {l : List ℕ}, decreasing l = true → l.Pairwise (· > ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    have h' : (Nat.blt b a && decreasing (b :: l)) = true := h
    rw [Bool.and_eq_true] at h'
    have ih := nodup_of_decreasing h'.2
    have hab := blt_iff.1 h'.1
    exact List.Pairwise.cons (fun c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hab
      · exact lt_trans (List.rel_of_pairwise_cons ih hc) hab) ih

/-- The angle, with the corner as an element of `Fin 3`. -/
lemma ang3_val (φ : Fin 3 → ℝ) (i : Fin 3) : ang3 φ i = φ i := by fin_cases i <;> rfl

/-- The computed logarithms are lower bounds of the radii. -/
lemma code_sound (h : InCell q w φ) {lam g c : ℕ} (hc : codeOk q lam g c = true) :
    (∀ k < 3, codeExp lam g c k < 2097152) ∧
      exp (comb w fun k => ex (codeExp lam g c k)) ≤ (codeLabel c).rad φ ^ 2 := by
  have hrange : ∀ k < 3, codeExp lam g c k < 2097152 := fun k _ => by
    have e : codeExp lam g c k = 1835008 - 4 * codeLog lam g c k := rfl
    omega
  refine ⟨hrange, ?_⟩
  rcases c with _ | c
  · have e : ∀ k, codeExp lam g 0 k = 1835008 := fun k => rfl
    have e0 : ex 1835008 = 0 := by unfold ex; norm_num
    simp [codeLabel, ExplicitLabel.rad, e, e0, comb]
  set X := codeCorner (c + 1) with hXdef
  have hX : X < 3 := Nat.mod_lt _ (by norm_num)
  set j := c / 9 with hj
  have hstep : codeStep (c + 1) = j + 1 := rfl
  have hc' : ∀ k < 3, (Nat.ble (codeLog lam g (c + 1) k) 458752 && (lamHi q lam X k &&
      (Nat.rec true (fun _ _ => and (lamLo q lam X k) (gOk lam g X k)) (codeKind (c + 1)) : Bool))) = true :=
    all3_iff.1 hc
  have hφ : ang3 φ X ∈ Set.Ioc 0 (π / 4) := ⟨h.pos X hX, (h.lt X hX).le⟩
  have ht := (trig_pos hφ).2.2.2
  -- everything follows from an upper bound for the logarithm
  have hlog : ∀ k < 3, codeLog lam g (c + 1) k ≤ 458752 := fun k hk => by
    have := hc' k hk; simp only [Bool.and_eq_true] at this; exact ble_iff.1 this.1
  have hex : (comb w fun k => ex (codeExp lam g (c + 1) k))
      = -4 * comb w fun k => (codeLog lam g (c + 1) k : ℝ) / 65536 := by
    have : ∀ k < 3, ex (codeExp lam g (c + 1) k) = -4 * ((codeLog lam g (c + 1) k : ℝ) / 65536) := fun k hk => by
      have hk' := hlog k hk
      rw [show codeExp lam g (c + 1) k = 1835008 - 4 * codeLog lam g (c + 1) k from rfl, ex_sub (by omega)]
      push_cast; ring
    rw [← comb_mul]
    simp only [comb, this 0 (by omega), this 1 (by omega), this 2 (by omega)]
  have hhi : ∀ k < 3, vert q X k ∈ Set.Ioc 0 (π / 4) ∧ lgt (vert q X k) ≤ lab lam X k / 65536 := fun k hk => by
    have := hc' k hk; simp only [Bool.and_eq_true] at this
    exact lamHi_sound h hX hk this.2.1
  have hcorner : ∀ i : Fin 3, i = ⟨codeCorner (c + 1), hX⟩ → φ i = ang3 φ X := fun i hi => by
    rw [← ang3_val φ i, hi]
  rw [hex]
  rcases hkind : codeKind (c + 1) with _ | m
  · -- a disc of the chain
    have hcl : ∀ k, codeLog lam g (c + 1) k = (j + 1) * lab lam X k := fun k => by
      change Nat.add (Nat.mul (codeStep (c + 1)) (lab lam X k)) (Nat.rec 0 (fun _ _ => lab g X k) (codeKind (c + 1))) = _
      rw [hkind]; rfl
    have hconv := (h.weights.jensen lgt_convex fun k hk => (hhi k hk).1).2
    rw [← h.ang_eq hX] at hconv
    have hbound : (j + 1) * lgt (ang3 φ X) ≤ comb w fun k => (codeLog lam g (c + 1) k : ℝ) / 65536 := by
      refine (mul_le_mul_of_nonneg_left (hconv.trans (h.weights.comb_le fun k hk => (hhi k hk).2)) (by positivity)).trans
        (le_of_eq ?_)
      rw [← comb_mul]; congr 1; funext k; rw [hcl]; push_cast; ring
    have hrad : (codeLabel (c + 1)).rad φ = tan (ang3 φ X) ^ (2 * (j + 1)) := by
      rw [codeLabel, ite_eq_right (Nat.succ_ne_zero c), ite_eq_left hkind]
      simp only [ExplicitLabel.rad, Nat.add_sub_cancel]
      rw [hcorner _ rfl]
    rw [hrad, ← pow_mul, ← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
    unfold lgt at hbound
    push_cast
    nlinarith
  · -- a disc between the chain and a side
    have hcl : ∀ k, codeLog lam g (c + 1) k = (j + 1) * lab lam X k + lab g X k := fun k => by
      change Nat.add (Nat.mul (codeStep (c + 1)) (lab lam X k)) (Nat.rec 0 (fun _ _ => lab g X k) (codeKind (c + 1))) = _
      rw [hkind]; rfl
    have hg : ∀ k < 3, log (1 + tan (vert q X k)) ≤ lab g X k / 65536 := fun k hk => by
      have := hc' k hk; simp only [Bool.and_eq_true] at this
      have h2 := this.2.2
      rw [hkind] at h2
      have h2 : (lamLo q lam X k && gOk lam g X k) = true := h2
      rw [Bool.and_eq_true] at h2
      exact gOk_sound (hhi k hk).1 h2.1 h2.2
    have hconv := (h.weights.jensen lgt_convex fun k hk => (hhi k hk).1).2
    have hconv' := (h.weights.jensen lgs_convex fun k hk => (hhi k hk).1).2
    rw [← h.ang_eq hX] at hconv hconv'
    have hbound : j * lgt (ang3 φ X) + lgs (ang3 φ X) ≤ comb w fun k => (codeLog lam g (c + 1) k : ℝ) / 65536 := by
      refine (add_le_add (mul_le_mul_of_nonneg_left hconv (Nat.cast_nonneg j)) hconv').trans ?_
      rw [← comb_mul, ← comb_add]
      refine h.weights.comb_le fun k hk => ?_
      have h1 := (hhi k hk).2
      have h2 := hg k hk
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ j + 1)
      rw [hcl]; push_cast
      unfold lgs; unfold lgt at h3 ⊢
      linarith
    have hrad : (codeLabel (c + 1)).rad φ = (tan (ang3 φ X) ^ (j + 1) / (1 + tan (ang3 φ X))) ^ 2 := by
      rw [codeLabel, ite_eq_right (Nat.succ_ne_zero c), ite_eq_right (by rw [hkind]; exact Nat.succ_ne_zero m)]
      simp only [ExplicitLabel.rad, Nat.add_sub_cancel]
      rw [hcorner _ rfl]
    rw [hrad, ← pow_mul, ← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow,
      log_div (by positivity) (by positivity), log_pow]
    unfold lgs lgt at hbound
    push_cast
    nlinarith

lemma sum_range_list (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- **The area.** -/
lemma areaOk_sound (h : InCell q w φ) {n sup lam g : ℕ} {codes : List ℕ} {ℓ : ℕ → ℝ}
    (hℓ : ∀ x < n, ℓ x ≤ lbl w sup x) (hc : ∀ c ∈ codes, codeOk q lam g c = true)
    (ha : areaOk n sup lam g codes = true) :
    ∑ x ∈ Finset.range n, exp (4 * ℓ x) < (codes.map fun c => (codeLabel c).rad φ ^ 2).sum := by
  have hw := h.weights
  -- the packing
  have h1 : 8589934592 * ∑ x ∈ Finset.range n, exp (4 * ℓ x)
      ≤ comb w fun k => ((sumOf (fun v => expU (Nat.mul 4 (lab sup v k))) (List.range n) : ℕ) : ℝ) := by
    simp only [sumOf_cast]
    rw [comb_sum, sum_range_list, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hx := Finset.mem_range.1 hx
    have e1 : exp (4 * ℓ x) ≤ exp (comb w fun k => 4 * val sup x k) := by
      rw [comb_mul]; exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (hℓ x hx) (by norm_num))
    have e2 := (hw.jensen convexOn_exp (x := fun k => 4 * val sup x k) fun _ _ => Set.mem_univ _).2
    refine (mul_le_mul_of_nonneg_left (e1.trans e2) (by norm_num)).trans ?_
    rw [← comb_mul]
    refine hw.comb_le fun k _ => ?_
    have hl := lab_lt sup x k
    have := (etab_bounds (y := 4 * lab sup x k) (by omega)).1
    rwa [show ex (4 * lab sup x k) = 4 * val sup x k by unfold ex val; push_cast; ring] at this
  -- the gasket discs
  have h2 : (comb w fun k => ((sumOf (fun c => expL (codeExp lam g c k)) codes : ℕ) : ℝ))
      - ((sumOf (fun c => expErr (codeExp lam g c)) codes : ℕ) : ℝ)
      ≤ 8589934592 * (codes.map fun c => (codeLabel c).rad φ ^ 2).sum := by
    simp only [sumOf_cast]
    rw [comb_sum]
    clear ha
    induction codes with
    | nil => simp [comb]
    | cons c codes ih =>
      have i1 := ih fun c hc' => hc c (List.mem_cons_of_mem _ hc')
      obtain ⟨hr, i2⟩ := code_sound h (hc c (by simp))
      have i3 := exp_interp hw hr
      simp only [List.map_cons, List.sum_cons]
      linarith
  have h3 : (comb w fun k => ((sumOf (fun v => expU (Nat.mul 4 (lab sup v k))) (List.range n) : ℕ) : ℝ)
      - ((sumOf (fun c => expL (codeExp lam g c k)) codes : ℕ) : ℝ))
      < -((sumOf (fun c => expErr (codeExp lam g c)) codes : ℕ) : ℝ) :=
    hw.comb_lt_const fun k hk => by
      have : (((sumOf (fun v => expU (Nat.mul 4 (lab sup v k))) (List.range n)
        + sumOf (fun c => expErr (codeExp lam g c)) codes : ℕ)) : ℝ)
        < ((sumOf (fun c => expL (codeExp lam g c k)) codes : ℕ) : ℝ) := by
        exact_mod_cast blt_iff.1 (all3_iff.1 ha k hk)
      push_cast at this; linarith
  rw [comb_sub] at h3
  linarith

/-! ### The length of side 2 -/

/-- Bounds for `cot 2φ = sinh (- log tan φ)` at a vertex. -/
lemma sinh_bound (h : InCell q w φ) {lam X k : ℕ} (hX : X < 2) (hk : k < 3) (hc : lamLo q lam X k = true) :
    ((expL (1835008 + (lab lam X k - 3)) - expU (1835008 - (lab lam X k - 3)) : ℕ) : ℝ)
      ≤ 17179869184 * cot2 (vert q X k) := by
  have hp := pi_pos
  have hv : vert q X k ∈ Set.Ioc 0 (π / 4) := ⟨by linarith [h.vert_ge hX hk], h.vert_le (by omega) hk⟩
  obtain ⟨hl, h1⟩ := lamLo_sound hv hc
  have h3 := (etab_bounds (y := 1835008 - (lab lam X k - 3)) (by omega)).1
  have h4 := (etab_bounds (y := 1835008 + (lab lam X k - 3)) (by omega)).2
  rw [ex_sub (by omega)] at h3
  rw [ex_add] at h4
  have h0 : (0 : ℝ) ≤ ((lab lam X k - 3 : ℕ) : ℝ) / 65536 := by positivity
  have e1 := exp_le_exp.2 h1
  have e2 := exp_le_exp.2 (neg_le_neg h1)
  have e3 := exp_le_exp.2 (h0.trans h1)
  have e4 := exp_le_exp.2 (neg_nonpos.2 (h0.trans h1))
  rw [cot2_eq hv]
  exact sub_cast_le (by linarith) (by linarith)

lemma cornerOk_sound (h : InCell q w φ) {lam sub v X : ℕ} {d : ℕ → ℕ} (hX : X < 2)
    (hc : cornerOk q lam sub v X d = true) :
    (1 - exp (2 * lbl w sub v)) * tan (2 * ang3 φ X) ≤ (comb w fun k => (d k : ℝ)) / 16777216 := by
  have hp := pi_pos
  have hw := h.weights
  let y : ℕ → ℕ := fun k => 2 * lab sub v k + 917504
  let t : ℕ → ℕ := fun k => expL (1835008 + (lab lam X k - 3)) - expU (1835008 - (lab lam X k - 3))
  let a : ℕ → ℕ := fun k => q k X
  -- the inequality at the vertices
  have hc : ∀ k < 3, (lamLo q lam X k && Nat.ble (288230376151711744 + (33554432 * expErr y
      + (2 + (max3 (d 0) (d 1) (d 2) * spread (a 0) (a 1) (a 2) ^ 2 / 7372
        + spread (d 0) (d 1) (d 2) * spread (t 0) (t 1) (t 2) / 16))))
      (33554432 * expL (y k) + d k * t k)) = true := all3_iff.1 hc
  have hlam : ∀ k < 3, lamLo q lam X k = true := fun k hk => (Bool.and_eq_true _ _ ▸ hc k hk).1
  set E1 := max3 (d 0) (d 1) (d 2) * spread (a 0) (a 1) (a 2) ^ 2 with hE1
  set E2 := spread (d 0) (d 1) (d 2) * spread (t 0) (t 1) (t 2) with hE2
  have hv : ∀ k < 3, 288230376151711744 + (33554432 * (expErr y : ℝ) + (2 + ((E1 / 7372 : ℕ) + (E2 / 16 : ℕ))))
      ≤ 33554432 * (expL (y k) : ℝ) + (d k : ℝ) * t k := fun k hk => by
    exact_mod_cast ble_iff.1 (Bool.and_eq_true _ _ ▸ hc k hk).2
  -- the exponential
  have hy : ∀ k < 3, y k < 2097152 := fun k _ => by have := lab_lt sub v k; simp only [y]; omega
  have hexp := exp_interp hw hy
  have hex : (comb w fun k => ex (y k)) = 2 * lbl w sub v := by
    unfold lbl; rw [← comb_mul]; congr 1; funext k; unfold ex val; push_cast [y]; ring
  rw [hex] at hexp
  -- the product
  obtain ⟨md, hmd⟩ := spread_spec d
  obtain ⟨mt, hmt⟩ := spread_spec t
  obtain ⟨ma, hma⟩ := spread_spec a
  have hcov := hw.covariance (x := fun k => (d k : ℝ)) (y := fun k => (t k : ℝ)) (a := md) (b := mt)
    (R := (spread (d 0) (d 1) (d 2) : ℝ) / 2) (R' := (spread (t 0) (t 1) (t 2) : ℝ) / 2) (by positivity) (by positivity)
    (fun k hk => by
      have h1 : (md : ℝ) ≤ d k := by exact_mod_cast (hmd k hk).1
      have h2 : (2 * d k : ℝ) ≤ 2 * md + spread (d 0) (d 1) (d 2) := by exact_mod_cast (hmd k hk).2
      constructor <;> linarith)
    (fun k hk => by
      have h1 : (mt : ℝ) ≤ t k := by exact_mod_cast (hmt k hk).1
      have h2 : (2 * t k : ℝ) ≤ 2 * mt + spread (t 0) (t 1) (t 2) := by exact_mod_cast (hmt k hk).2
      constructor <;> linarith)
  -- the cotangent
  set s : ℝ := (spread (a 0) (a 1) (a 2) : ℝ) with hs
  have ht := hw.comb_le fun k hk => sinh_bound h hX hk (hlam k hk)
  rw [comb_mul] at ht
  have hcot := hw.interp (by norm_num) cot2_concave (fun k hk => ⟨h.vert_ge hX hk, h.vert_le (by omega) hk⟩)
    (a := π / 25165824 * ma) (R := π / 25165824 * (s / 2)) fun k hk => by
      have h1 : (ma : ℝ) ≤ q k X := by exact_mod_cast (hma k hk).1
      have h2 : (2 * q k X : ℝ) ≤ 2 * ma + s := by rw [hs]; exact_mod_cast (hma k hk).2
      have hq : (0 : ℝ) ≤ π / 25165824 := by positivity
      constructor
      · exact mul_le_mul_of_nonneg_left h1 hq
      · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hq
  have hneg : comb w (fun k => -cot2 (vert q X k)) = -comb w fun k => cot2 (vert q X k) := by unfold comb; ring
  rw [hneg, ← h.ang_eq (by omega)] at hcot
  -- put together
  set D := comb w fun k => (d k : ℝ) with hD
  set e := exp (2 * lbl w sub v)
  have hD0 : 0 ≤ D := hw.const_le_comb fun k _ => Nat.cast_nonneg _
  have hDmax : D ≤ (max3 (d 0) (d 1) (d 2) : ℕ) := hw.comb_le_const fun k hk => by exact_mod_cast le_max3 d k hk
  have hf1 := real_le_div (a := E1) (b := 7372) (by norm_num)
  have hf2 := real_le_div (a := E2) (b := 16) (by norm_num)
  have hE1' : (E1 : ℝ) = (max3 (d 0) (d 1) (d 2) : ℕ) * s ^ 2 := by rw [hE1, hs]; push_cast; ring
  have hE2' : (E2 : ℝ) = (spread (d 0) (d 1) (d 2) : ℝ) * (spread (t 0) (t 1) (t 2) : ℝ) := by rw [hE2]; push_cast; ring
  have hsum := hw.const_le_comb hv
  rw [comb_add, comb_mul] at hsum
  have hpi2 : π ^ 2 ≤ 9.8697 := by have := pi_lt_d4; have := pi_gt_three; norm_num at *; nlinarith
  have hD2 : D * (17179869184 * (16 * (π / 25165824 * (s / 2)) ^ 2 / 8)) ≤ E1 / 7372 := by
    rw [hE1']
    have h1 : 17179869184 * (16 * (π / 25165824 * (s / 2)) ^ 2 / 8) ≤ s ^ 2 / 7372 := by
      have := mul_le_mul_of_nonneg_right hpi2 (sq_nonneg s); nlinarith
    calc _ ≤ D * (s ^ 2 / 7372) := mul_le_mul_of_nonneg_left h1 hD0
      _ ≤ (max3 (d 0) (d 1) (d 2) : ℕ) * (s ^ 2 / 7372) := mul_le_mul_of_nonneg_right hDmax (by positivity)
      _ = _ := by ring
  have hT : (comb w fun k => (t k : ℝ)) ≤ 17179869184 * (cot2 (ang3 φ X) + 16 * (π / 25165824 * (s / 2)) ^ 2 / 8) := by
    refine ht.trans ?_; linarith
  have hDT := mul_le_mul_of_nonneg_left hT hD0
  push_cast at hf1 hf2
  have hfinal : 16777216 * (1 - e) ≤ D * cot2 (ang3 φ X) := by
    rw [hE2'] at hf2
    nlinarith
  -- divide by the cotangent
  have hφ : ang3 φ X ∈ Set.Ioc 0 (π / 4) := ⟨h.pos X (by omega), (h.lt X (by omega)).le⟩
  have hsin : 0 < sin (2 * ang3 φ X) := sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  have hcos : 0 < cos (2 * ang3 φ X) := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [h.lt X (by omega)]⟩
  rw [cot2] at hfinal
  rw [tan_eq_sin_div_cos, le_div_iff₀ (by norm_num), mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hcos]
  rw [mul_div_assoc', le_div_iff₀ hsin] at hfinal
  linarith

/-- **The length.** Labels larger than `sub` make side `2` too long. -/
lemma lengthOk_sound (h : InCell q w φ) {chain : List ℕ} {lam mask sub d : ℕ} (hne : chain ≠ []) {ℓ : ℕ → ℝ}
    (hℓ : ∀ x ∈ chain, absent mask x = false → lbl w sub x < ℓ x)
    (hlen : ∀ a l, chain = a :: l → (1 - exp (2 * ℓ a)) * tan (2 * φ 1)
      + (1 - exp (2 * ℓ ((a :: l).getLast (by simp)))) * tan (2 * φ 0) = 2 * links ℓ a l)
    (hc : lengthOk q chain lam mask sub d = true) : False := by
  have hp := pi_pos
  have hw := h.weights
  obtain ⟨B, l, rfl⟩ : ∃ a l, chain = a :: l := List.exists_cons_of_ne_nil hne
  have hlast : (B :: l).getLastD 0 = (B :: l).getLast (by simp) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp), Option.getD_some]
  set A := (B :: l).getLast (by simp) with hA
  have hlen := hlen B l rfl
  let dA : ℕ → ℕ := fun k => Nat.mod (Nat.shiftRight d (Nat.mul 32 k)) 4294967296
  let dB : ℕ → ℕ := fun k => Nat.mod (Nat.shiftRight d (Nat.mul 32 (Nat.add 3 k))) 4294967296
  have hc : (!absent mask ((B :: l).getLastD 0) && (!absent mask B && (cornerOk q lam sub ((B :: l).getLastD 0) 0 dA &&
      (cornerOk q lam sub B 1 dB && all3 fun k => Nat.ble
        (256 * (dA k + dB k) + sumOf (fun p => expErr (pairExp sub p)) (pairs mask (B :: l)))
        (sumOf (fun p => expL (pairExp sub p k)) (pairs mask (B :: l))))))) = true := hc
  rw [hlast] at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨hmA, hmB, hcA, hcB, hsum⟩ := hc
  have h1 := cornerOk_sound h (by norm_num) hcA
  have h2 := cornerOk_sound h (by norm_num) hcB
  have hAm : A ∈ B :: l := List.getLast_mem _
  have lA := hℓ A hAm hmA
  have lB := hℓ B (by simp) hmB
  -- the two corners
  have htan : ∀ X < 3, 0 < tan (2 * ang3 φ X) := fun X hX =>
    tan_pos_of_pos_of_lt_pi_div_two (by linarith [h.pos X hX]) (by linarith [h.lt X hX])
  have s1 : (1 - exp (2 * ℓ A)) * tan (2 * φ 0) < (1 - exp (2 * lbl w sub A)) * tan (2 * ang3 φ 0) :=
    mul_lt_mul_of_pos_right (by have := exp_lt_exp.2 (mul_lt_mul_of_pos_left lA two_pos); linarith) (htan 0 (by omega))
  have s2 : (1 - exp (2 * ℓ B)) * tan (2 * φ 1) < (1 - exp (2 * lbl w sub B)) * tan (2 * ang3 φ 1) :=
    mul_lt_mul_of_pos_right (by have := exp_lt_exp.2 (mul_lt_mul_of_pos_left lB two_pos); linarith) (htan 1 (by omega))
  -- the links
  have h3 := links_ge (s := lbl w sub) (mask := mask) l B fun x hx hm => (hℓ x hx hm).le
  have h4 : (comb w fun k => ((sumOf (fun p => expL (pairExp sub p k)) (pairs mask (B :: l)) : ℕ) : ℝ))
      - ((sumOf (fun p => expErr (pairExp sub p)) (pairs mask (B :: l)) : ℕ) : ℝ)
      ≤ 8589934592 * ((pairs mask (B :: l)).map fun p => exp (lbl w sub p.1 + lbl w sub p.2)).sum := by
    simp only [sumOf_cast]
    rw [comb_sum]
    generalize pairs mask (B :: l) = ps
    induction ps with
    | nil => simp [comb]
    | cons p ps ih =>
      have i3 := exp_interp hw (y := pairExp sub p) fun k _ => by
        have e1 := lab_lt sub p.1 k
        have e2 := lab_lt sub p.2 k
        rw [show pairExp sub p k = lab sub p.1 k + lab sub p.2 k + 917504 from rfl]; omega
      have e : (comb w fun k => ex (pairExp sub p k)) = lbl w sub p.1 + lbl w sub p.2 := by
        unfold lbl; rw [← comb_add]; congr 1; funext k
        rw [show pairExp sub p k = lab sub p.1 k + lab sub p.2 k + 917504 from rfl]
        unfold ex val; push_cast; ring
      rw [e] at i3
      simp only [List.map_cons, List.sum_cons]
      linarith
  have h5 := hw.comb_le fun k hk => (show (256 * ((dA k : ℝ) + dB k)
      + ((sumOf (fun p => expErr (pairExp sub p)) (pairs mask (B :: l)) : ℕ) : ℝ))
      ≤ ((sumOf (fun p => expL (pairExp sub p k)) (pairs mask (B :: l)) : ℕ) : ℝ) by
    exact_mod_cast ble_iff.1 (all3_iff.1 hsum k hk))
  rw [comb_add, hw.comb_const, comb_mul, comb_add] at h5
  linarith

/-! ### The cell -/

/-- The conditions of `graphOk`. -/
structure Graph.Fine (G : Graph) (n N : ℕ) : Prop where
  fst : G.nodes.map Prod.fst = List.range N
  le : n ≤ N
  nodes : ∀ nd ∈ G.nodes, (∀ p ∈ nd.2.1, p.1 < N ∧ p.2 ≤ 2) ∧ ∀ X ∈ nd.2.2, X < 3
  chain : ∀ v ∈ G.chain, v < n
  ne : G.chain ≠ []

lemma graphOk_sound {G : Graph} {n : ℕ} (hc : graphOk G n = true) : Graph.Fine G n G.nodes.length := by
  simp only [graphOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  refine ⟨h1, ble_iff.1 h2, fun nd hnd => ?_, fun v hv => blt_iff.1 (allOf_iff.1 h4 v hv), fun h => ?_⟩
  · have := allOf_iff.1 h3 nd hnd
    rw [Bool.and_eq_true] at this
    refine ⟨fun p hp => ?_, fun X hX => blt_iff.1 (allOf_iff.1 this.2 X hX)⟩
    have hp := allOf_iff.1 this.1 p hp
    rw [Bool.and_eq_true] at hp
    exact ⟨blt_iff.1 hp.1, ble_iff.1 hp.2⟩
  · rw [h] at h5; exact absurd h5 (by decide)

/-- **A cell accepted by the checker**: `n` gasket discs are better than the packing. -/
theorem cell_sound {G : Graph} {n N : ℕ} (hG : Graph.Fine G n N) (h : InCell q w φ) {c : Cell}
    (hc : cellOk G n q c = true) {ℓ : ℕ → ℝ} (hℓ : G.Solves n φ ℓ) :
    ∃ l : List ExplicitLabel, l.Nodup ∧ l.length = n ∧
      ∑ x ∈ Finset.range n, exp (4 * ℓ x) < (l.map fun a => a.rad φ ^ 2).sum := by
  simp only [cellOk, Bool.and_eq_true] at hc
  obtain ⟨hsup, hv0, hlen, hdec, hcodes, harea⟩ := hc
  have hlt : ∀ nd ∈ G.nodes, ∀ p ∈ nd.2.1, p.1 < N := fun nd hnd p hp => ((hG.nodes nd hnd).1 p hp).1
  have hcodes := allOf_iff.1 hcodes
  -- the node `v0`
  have h0 : ℓ c.v0 ≤ lbl w c.sup c.v0 := by
    split at hv0
    · rw [Bool.and_eq_true] at hv0
      refine (hℓ.le _ (blt_iff.1 hv0.1)).trans (h.weights.const_le_comb fun k hk => ?_)
      have : (458752 : ℝ) ≤ lab c.sup c.v0 k := by exact_mod_cast ble_iff.1 (all3_iff.1 hv0.2 k hk)
      unfold val; linarith
    · next mask sub d hsub =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv0
      obtain ⟨hm0, hle, hnodes, hlength⟩ := hv0
      have h1 : lbl w sub c.v0 ≤ lbl w c.sup c.v0 := h.weights.comb_le fun k hk => by
        have : (lab sub c.v0 k : ℝ) ≤ lab c.sup c.v0 k := by exact_mod_cast ble_iff.1 (all3_iff.1 hle k hk)
        unfold val; linarith
      by_contra hcon
      have h2 := sub_principle (φ := φ) (ℓ := ℓ) (s := lbl w sub) (v₀ := c.v0) (mask := mask) hG.fst hlt
        (fun nd hnd hne hm => by
          have := allOf_iff.1 hnodes nd hnd
          simp only [Bool.or_eq_true] at this
          rcases this with h3 | h3 | h3
          · exact absurd (beq_iff.1 h3) hne
          · rw [hm] at h3; exact absurd h3 (by simp)
          · exact nodeSub_sound h (fun p hp => ((hG.nodes nd hnd).1 p (List.mem_filter.1 hp).1).2)
              (hG.nodes nd hnd).2 h3)
        hℓ.node (by linarith)
      exact lengthOk_sound h hG.ne (fun x hx hm => h2 x ((hG.chain x hx).trans_le hG.le) hm) hℓ.length hlength
  -- the other nodes
  have h1 := sup_principle (φ := φ) (ℓ := ℓ) (S := lbl w c.sup) (v₀ := c.v0) hG.fst hlt
    (fun nd hnd hne => by
      have := allOf_iff.1 hsup nd hnd
      rw [Bool.or_eq_true] at this
      exact nodeSup_sound h (fun p hp => ((hG.nodes nd hnd).1 p hp).2) (hG.nodes nd hnd).2
        (this.resolve_left fun h3 => hne (beq_iff.1 h3)))
    hℓ.node h0
  refine ⟨c.codes.map codeLabel, ?_, by rw [List.length_map]; exact beq_iff.1 hlen, ?_⟩
  · exact List.Nodup.map codeLabel_injective ((nodup_of_decreasing hdec).imp fun hab => ne_of_gt hab)
  · rw [List.map_map]
    exact areaOk_sound h (fun x hx => h1 x (hx.trans_le hG.le)) hcodes harea

end Malfatti.Cert
