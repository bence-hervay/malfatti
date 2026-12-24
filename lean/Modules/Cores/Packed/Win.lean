import Modules.Cores.Packed.Areas

/-!
# One cell of the packed checker

`win_sound`: if the discs at the three corners pass their checks and `win` says `true`, the core loses for every shape in the cell, for all numbers of discs for which the cell has bounds.
-/

namespace Malfatti

namespace Cores

namespace Packed

open Finset
open Check (Three Tree)

variable {w : Fin 3 → ℝ} {K : Kind} {J : Job} {a b : Param} {D E : ℕ} {d e : Shape}

/-! ### The remaining tests -/

lemma radius_eq (hd : ShapeDigits K J a D d) {i : ℕ} (hi : i < J.m) : radius d i = R J.m D (i + 3) := by
  have h : radius d i = (d.r >>> (128 * (i + 3))) % 2 ^ 128 := rfl
  rw [h, hd.r, col, num_digit (fun v _ => (R_lt J.m D v).trans (by norm_num)) (by omega)]

/-- The discs in the mask have radii of at most `θ`. -/
lemma upTo_sound (hd : ShapeDigits K J a D d) {θ mask : ℕ} (hθ : θ ≤ 2 ^ 60) (h : upTo J.m θ d mask = true) {i : ℕ} (hi : i < J.m) (hm : Sub (disc i) mask) : radius d i ≤ θ := by
  have hv : IsDisc J.m (i + 3) := ⟨by omega, by omega⟩
  have h1 : mask.testBit (128 * (i + 3) + 127) = true := hm _ Nat.testBit_two_pow_self
  have h2 : cols J.m top + cols J.m θ - d.r = col (J.m + 4) (fun u => if IsDisc J.m u then 2 ^ 127 else 0) + col (J.m + 4) (fun u => if IsDisc J.m u then θ else 0) - col (J.m + 4) (R J.m D) := by
    rw [hd.r, cols_col, cols_col, top_eq]
  have h3 := le_of_test_col (M := J.m + 4) h h2 (fun u _ => by split <;> norm_num) (fun u _ => by split <;> omega)
    (fun u _ => by
      have := R_lt J.m D u
      by_cases hu : IsDisc J.m u
      · simp only [hu, ite_true]; omega
      · simp only [R, piece_zero _ _ _ hu]; omega) (u := i + 3) (by omega) h1 ((R_lt J.m D _).trans (by norm_num))
  rw [radius_eq hd hi]
  simpa only [hv, ite_true] using h3

/-- The sum of the products of the radii at two corners. -/
lemma dot_eq (hd : ShapeDigits K J a D d) (he : ShapeDigits K J b E e) (hk : J.k ≤ J.m) (hm : J.m ≤ 1024) : dot J d e = ∑ v ∈ range (J.k + 3), R J.m D v * R J.m E v := by
  have h : dot J d e = total (128 * (J.m + 4 + 1)) (Nat.mul d.r e.r' &&& diag J.m J.k (2 ^ 128 - 1)) := rfl
  have hRR : ∀ u v, R J.m D u * R J.m E v ≤ 2 ^ 44 := fun u v => mul_le_pow (R_lt J.m D u) (R_lt J.m E v)
  have hF : ∀ u < J.m + 4, ∀ v < J.m + 4, R J.m D u * R J.m E v < 2 ^ 128 := fun u _ v _ => (hRR u v).trans_lt (by norm_num)
  rw [h, hd.r, he.r', Nat.mul_eq, col_mul_row, diag_eq J.m J.k hk, ← total_diag (n := J.k + 3) (F := fun u v => R J.m D u * R J.m E v) (by omega) (by omega) hF]
  · congr 1
    rw [mat_land (by omega) hF fun u _ v _ => by split <;> norm_num, mat_land (by omega) hF fun u _ v _ => by split <;> norm_num]
    refine mat_congr fun u _ v _ => ?_
    by_cases hv : 3 ≤ v
    · simp only [IsDisc, hv, true_and]
    · have : R J.m E v = 0 := piece_zero _ _ _ fun h => hv h.1
      simp [this]
  · refine sum_lt_of (b := 2 ^ 44) (fun v => hRR v v) ?_
    have h1 : (J.k + 3) * 2 ^ 44 ≤ 1027 * 2 ^ 44 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ 128 ≤ 2 ^ (128 * (J.m + 4 + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    generalize 2 ^ (128 * (J.m + 4 + 1)) = A at *
    omega

/-- The disc `v` of the core touches the outer node `u`. -/
def touches (J : Job) (u v : ℕ) : Prop := IsDisc J.m v ∧ J.core.testBit (place J.m u v) = true

instance (J : Job) (u v : ℕ) : Decidable (touches J u v) := inferInstanceAs (Decidable (_ ∧ _))

lemma mul_col (c M : ℕ) (f : ℕ → ℕ) : c * col M f = col M fun u => c * f u := mul_num _ _ _ _
lemma col_add (M : ℕ) (f g : ℕ → ℕ) : col M f + col M g = col M fun u => f u + g u := num_add _ _ _ _

/-- `t` is large enough for the discs at the outer nodes. -/
lemma sumsOK_sound {h : ℕ} {t : Three} {d : Fin 3 → Shape} {a : Fin 3 → Param} {D : Fin 3 → ℕ} (hm : J.m ≤ 1024) (hh : h ≤ 2 ^ 60) (ht : t.a ≤ 2 ^ 60 ∧ t.b ≤ 2 ^ 60 ∧ t.c ≤ 2 ^ 60) (hd : ∀ k, ShapeDigits K J (a k) (D k) (d k))
    (hs : sumsOK J h t (d 0) (d 1) (d 2) = true) {u : ℕ} (hu : u < 3) (k : Fin 3) : ∑ v ∈ range (J.m + 4), (if touches J u v then 2 * R J.m (D k) v + h else 0) ≤ dig3 t.a t.b t.c u := by
  simp only [sumsOK, Bool.and_eq_true] at hs
  obtain ⟨h0, h1, h2⟩ := hs
  -- the number of discs at the nodes
  have hn : total (128 * (J.m + 4)) (outer J.m J.core >>> 127) = col (J.m + 4) fun u => if u < 3 then ∑ v ∈ range (J.m + 4), (if touches J u v then 1 else 0) else 0 := by
    have : outer J.m J.core >>> 127 = mat (J.m + 4) fun u v => if u < 3 then (if touches J u v then 1 else 0) else 0 := by
      rw [outer_one]; refine mat_congr fun u _ v _ => ?_
      by_cases hu : u < 3
      · rw [ite_eq_left hu]; exact if_congr (by simp [hu, touches]) rfl rfl
      · simp [hu]
    rw [this, total_rows (by omega)]
    · exact num_congr fun u _ => by split <;> simp
    · intro u v hu; exact ite_eq_right (by omega)
    · intro u
      refine sum_lt_of (b := 1) (fun v => by split <;> [split; skip] <;> norm_num) ?_
      calc (J.m + 4) * 1 ≤ 1028 := by omega
        _ < _ := by norm_num
  have key : ∀ k, test (Nat.sub (Nat.sub (Nat.add (nodes top) (pack3 t.a t.b t.c)) (Nat.mul (total (128 * (J.m + 4)) (outer J.m J.core >>> 127)) h)) (Nat.mul 2 (d k).sums)) (nodes top) = true := fun k => by
    fin_cases k; exacts [h0, h1, h2]
  set n : ℕ → ℕ := fun u => ∑ v ∈ range (J.m + 4), (if touches J u v then 1 else 0) with hndef
  set ρ : ℕ → ℕ := fun u => ∑ v ∈ range (J.m + 4), radiusAt J.m (D k) J.core u v with hρdef
  have hcu : ∀ u, n u ≤ 1028 := fun u => by
    refine (sum_le_card_nsmul _ _ 1 fun v _ => by split <;> norm_num).trans ?_
    simp; omega
  have hru : ∀ u, ρ u < 2 ^ 40 := fun u => by
    refine sum_lt_of (b := 2 ^ 22) (fun v => ?_) ?_
    · unfold radiusAt; split
      exacts [(R_lt J.m (D k) v).le, by norm_num]
    · calc (J.m + 4) * 2 ^ 22 ≤ 1028 * 2 ^ 22 := Nat.mul_le_mul_right _ (by omega)
        _ < _ := by norm_num
  have hnh : ∀ u, n u * h ≤ 2 ^ 71 := fun u => by
    calc n u * h ≤ 1028 * 2 ^ 60 := Nat.mul_le_mul (hcu u) hh
      _ ≤ _ := by norm_num
  have e : Nat.sub (Nat.sub (Nat.add (nodes top) (pack3 t.a t.b t.c)) (Nat.mul (total (128 * (J.m + 4)) (outer J.m J.core >>> 127)) h)) (Nat.mul 2 (d k).sums)
      = col (J.m + 4) (fun u => if u < 3 then 2 ^ 127 else 0) + col (J.m + 4) (dig3 t.a t.b t.c) - col (J.m + 4) (fun u => (if u < 3 then n u * h else 0) + if u < 3 then 2 * ρ u else 0) := by
    rw [hn, (hd k).sums, nodes_col top J.m, pack3_col _ _ _ J.m, top_eq, Nat.mul_eq, Nat.mul_eq, mul_comm _ h, mul_col, mul_col]
    simp only [Nat.sub_eq, Nat.add_eq]
    rw [Nat.sub_sub, col_add _ (fun u => h * _)]
    congr 1
    refine num_congr fun u _ => ?_
    by_cases hu : u < 3
    · simp only [hu, ite_true]; rw [mul_comm h]
    · simp [hu]
  have ht' : ∀ u, dig3 t.a t.b t.c u ≤ 2 ^ 60 := fun u => by unfold dig3; split_ifs; exacts [ht.1, ht.2.1, ht.2.2, by positivity]
  have h3 := le_of_test_col (M := J.m + 4) (key k) e (fun u _ => by split <;> norm_num) (fun u _ => by have := ht' u; omega)
    (fun u _ => by have := hnh u; have := hru u; by_cases hu : u < 3 <;> simp only [hu, ite_true, ite_false] <;> omega) (u := u) (by omega)
    (by rw [nodes_col top J.m, col, testBit_num_add (by norm_num) fun u _ => by split; exacts [top_lt, by norm_num]]; simp [hu, show u < J.m + 4 by omega, testBit_top])
    (by have := hnh u; have := hru u; simp only [hu, ite_true]; omega)
  simp only [hu, ite_true] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [hndef, hρdef, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : IsDisc J.m v
  · by_cases hc : J.core.testBit (place J.m u v) = true
    · simp [touches, radiusAt, hv, hc]; ring
    · simp [touches, radiusAt, hc]
  · have : R J.m (D k) v = 0 := piece_zero _ _ _ hv
    simp [touches, radiusAt, hv, this]

/-! ### Bounds for the numbers in a proposal -/

lemma gap_le {a b : ℕ} (ha : a ≤ 2 ^ 17) (hb : b ≤ 2 ^ 17) : gap a b ≤ 2 ^ 35 := by
  have h : gap a b = a * a + b * b - 2 * a * b := rfl
  have h1 : a * a ≤ 2 ^ 17 * 2 ^ 17 := Nat.mul_le_mul ha ha
  have h2 : b * b ≤ 2 ^ 17 * 2 ^ 17 := Nat.mul_le_mul hb hb
  rw [h]; omega

lemma max3_le {a b c n : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) : max3 a b c ≤ n := by
  have h : ∀ {a b : ℕ}, a ≤ n → b ≤ n → max2 a b ≤ n := fun {a b} ha hb => by unfold max2; cases Nat.ble a b; exacts [ha, hb]
  exact h ha (h hb hc)

lemma least_le {a b c : ℕ} (ha : a ≤ 2 ^ 17) : least a b c ≤ 2 ^ 53 := by
  have h : least a b c = 2 ^ 32 + min3 a b c * min3 a b c := rfl
  have h1 : min3 a b c ≤ 2 ^ 17 := (min3_le' ![a, b, c] 0).trans ha
  have h2 : min3 a b c * min3 a b c ≤ 2 ^ 17 * 2 ^ 17 := Nat.mul_le_mul h1 h1
  rw [h]; omega

/-- The numbers in `need` are small. -/
lemma need_le (K : Kind) {a : Fin 3 → Param} (hp : ∀ k, (a k).p ≤ 2 ^ 17) (hq : ∀ k, (a k).q ≤ 2 ^ 17) :
    let N := need K (a 0) (a 1) (a 2)
    N.c₁ ≤ 2 ^ 53 ∧ N.c₂ ≤ 2 ^ 53 ∧ N.κ₀ ≤ 2 ^ 34 ∧ N.κ₂ ≤ 2 ^ 34 := by
  have hm : max3 (a 0).p (a 1).p (a 2).p ≤ 2 ^ 17 := max3_le (hp 0) (hp 1) (hp 2)
  have hs : ∀ k, (a k).q * (a k).q - 0x10000 * (a k).p ≤ 2 ^ 34 := fun k => by
    have : (a k).q * (a k).q ≤ 2 ^ 17 * 2 ^ 17 := Nat.mul_le_mul (hq k) (hq k)
    omega
  cases K
  · exact ⟨least_le (hq 0), least_le (hp 0), Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨least_le (hq 0), least_le (hp 0), (Nat.mul_le_mul hm hm).trans (by norm_num), Nat.zero_le _⟩
  · refine ⟨Nat.zero_le _, le_of_eq (by rfl), ?_, max3_le (hs 0) (hs 1) (hs 2)⟩
    exact (Nat.mul_le_mul_left 0x10000 hm).trans (by norm_num)

lemma growthAt_lt {N : Need} (h1 : N.c₁ ≤ 2 ^ 53) (h2 : N.c₂ ≤ 2 ^ 53) {g : Three} (hg : sum3 g ≤ 2 ^ 62) (u : ℕ) : growthAt N g u < 2 ^ 120 := by
  have hg : g.a + (g.b + g.c) ≤ 2 ^ 62 := hg
  have k : ∀ {c x : ℕ}, c ≤ 2 ^ 53 → x ≤ 2 ^ 62 → c * x < 2 ^ 120 := fun hc hx => (Nat.mul_le_mul hc hx).trans_lt (by norm_num)
  unfold growthAt dig3
  split_ifs
  exacts [k le_rfl (by omega), k h1 (by omega), k h2 (by omega), by norm_num]

lemma fixAt_lt {K : Kind} {N : Need} (h1 : N.κ₀ ≤ 2 ^ 34) (h2 : N.κ₂ ≤ 2 ^ 34) {low ε : ℕ} (hl : low ≤ 2 ^ 24) (hε : ε ≤ 2 ^ 60) {a b : Param} (hap : a.p ≤ 2 ^ 17) (haq : a.q ≤ 2 ^ 17) (hbp : b.p ≤ 2 ^ 17) (hbq : b.q ≤ 2 ^ 17) (u : ℕ) :
    fixAt K N low ε a b u < 2 ^ 120 := by
  have kp : low * gap a.p b.p ≤ 2 ^ 24 * 2 ^ 35 := Nat.mul_le_mul hl (gap_le hap hbp)
  have kq : low * gap a.q b.q ≤ 2 ^ 24 * 2 ^ 35 := Nat.mul_le_mul hl (gap_le haq hbq)
  have k0 : N.κ₀ * ε ≤ 2 ^ 34 * 2 ^ 60 := Nat.mul_le_mul h1 hε
  have k2 : N.κ₂ * ε ≤ 2 ^ 34 * 2 ^ 60 := Nat.mul_le_mul h2 hε
  cases K <;> simp only [fixAt, dig3] <;> split_ifs <;> omega

/-! ### The discs in the faces -/

/-- What `moreOK` says for `j + 1` discs in the faces. -/
def MoreOK (J : Job) (g : Three) (h : ℕ) (f : Form) (d₀ d₁ d₂ : Shape) (j : ℕ) (b : List Three) : Prop :=
  ∃ (I : List ℕ) (θ : Three), 0 < J.often ∧ sum3 θ ≤ 2 ^ 60 ∧ I.length ≤ j + 1 ∧
    (let rest := J.often ||| Nat.xor J.once (fold Nat.xor disc I)
    upTo J.m θ.a d₀ rest = true ∧ upTo J.m θ.b d₁ rest = true ∧ upTo J.m θ.c d₂ rest = true) ∧
    anyBelow (discs g h θ d₀ d₁ d₂ I (f.add (discForm (j + 1 - I.length) g h θ))) b = true

lemma moreOK_sound {g : Three} {h : ℕ} {f : Form} {d₀ d₁ d₂ : Shape} : ∀ {j : ℕ} {l : List (List ℕ × Three)} {low : List (List Three)}, moreOK J g h f d₀ d₁ d₂ j l low = true →
    ∀ i < low.length, MoreOK J g h f d₀ d₁ d₂ (j + i) (low.getD i [])
  | _, _, [], _, i, hi => absurd hi (by simp)
  | j, [], b :: low, h, _, _ => by simp [moreOK] at h
  | j, (I, θ) :: l, b :: low, h, i, hi => by
    simp only [moreOK, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
    match i with
    | 0 => exact ⟨I, θ, blt_iff h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, ⟨h4, h5, h6⟩, h7⟩
    | i + 1 =>
      have := moreOK_sound h8 i (by simpa using hi)
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact this

lemma testBit_disc (i p : ℕ) : (disc i).testBit p = decide (128 * (i + 3) + 127 = p) := by
  show (2 ^ (128 * (i + 3) + 127)).testBit p = _
  rw [Nat.testBit_two_pow]

lemma testBit_xor_discs {i : ℕ} : ∀ {I : List ℕ}, i ∉ I → (fold Nat.xor disc I).testBit (128 * (i + 3) + 127) = false
  | [], _ => Nat.zero_testBit _
  | j :: I, h => by
    show (disc j ^^^ fold Nat.xor disc I).testBit _ = false
    rw [Nat.testBit_xor, testBit_xor_discs fun h' => h (by simp [h']), testBit_disc]
    have : j ≠ i := fun e => h (by simp [e])
    simp; omega

/-- A disc that is not in `I` is still in the mask. -/
lemma sub_rest {i : ℕ} {I : List ℕ} (h : Sub (disc i) J.often ∨ (Sub (disc i) J.once ∧ i ∉ I)) : Sub (disc i) (J.often ||| Nat.xor J.once (fold Nat.xor disc I)) := fun p hp => by
  rw [testBit_disc] at hp
  obtain rfl := of_decide_eq_true hp
  have hb : (disc i).testBit (128 * (i + 3) + 127) = true := by rw [testBit_disc]; simp
  rw [Nat.testBit_or]
  rcases h with h | ⟨h, hi⟩
  · rw [h _ hb, Bool.true_or]
  · have : (Nat.xor J.once (fold Nat.xor disc I)).testBit (128 * (i + 3) + 127) = true := by
      show (J.once ^^^ fold Nat.xor disc I).testBit _ = true
      rw [Nat.testBit_xor, testBit_xor_discs hi, h _ hb]; rfl
    rw [this, Bool.or_true]

lemma radius_zero (hd : ShapeDigits K J a D d) {i : ℕ} (hi : J.m ≤ i) : radius d i = 0 := by
  have h : radius d i = (d.r >>> (128 * (i + 3))) % 2 ^ 128 := rfl
  have h1 : ∀ v < J.m + 4, R J.m D v < 2 ^ 128 := fun v _ => (R_lt J.m D v).trans (by norm_num)
  rw [h, hd.r, col]
  by_cases h2 : i + 3 < J.m + 4
  · rw [num_digit h1 h2]; exact piece_zero _ _ _ fun h => by have := h.2; omega
  · have : num 128 (R J.m D) (J.m + 4) < 2 ^ (128 * (i + 3)) := (num_lt h1).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt this, Nat.zero_mod]

lemma radius_eq' (hd : ShapeDigits K J a D d) (i : ℕ) : radius d i = R J.m D (i + 3) := by
  by_cases hi : i < J.m
  · exact radius_eq hd hi
  · rw [radius_zero hd (by omega)]; exact (piece_zero _ _ _ fun h => by have := h.2; omega).symm

lemma upTo_sound' (hd : ShapeDigits K J a D d) {θ mask : ℕ} (hθ : θ ≤ 2 ^ 60) (h : upTo J.m θ d mask = true) {i : ℕ} (hm : Sub (disc i) mask) : radius d i ≤ θ := by
  by_cases hi : i < J.m
  · exact upTo_sound hd hθ h hi hm
  · rw [radius_zero hd (by omega)]; exact Nat.zero_le _

/-! ### The discs for a shape in the cell -/

/-- The three numbers of the pairs `01`, `02`, `12`. -/
def growths (W : Win) : Fin 3 → Three := ![W.g₀₁, W.g₀₂, W.g₁₂]

/-- The disc `i` grows for its outer nodes; a disc in a face for all three. -/
def grows (J : Job) (u i : ℕ) : Prop := touches J u (i + 3) ∨ J.k ≤ i

instance (J : Job) (u i : ℕ) : Decidable (grows J u i) := inferInstanceAs (Decidable (_ ∨ _))

/-- The growth of the disc `i` for the pairs of corners. -/
noncomputable def growth (J : Job) (W : Win) (i : ℕ) (j : Fin 3) : ℝ := ∑ u ∈ range 3, if grows J u i then growthR (growths W) u j else 0

lemma growthR_nonneg (gs : Fin 3 → Three) (u : ℕ) (j : Fin 3) : 0 ≤ growthR gs u j := by unfold growthR; positivity

lemma growth_nonneg (J : Job) (W : Win) (i : ℕ) (j : Fin 3) : 0 ≤ growth J W i j := sum_nonneg fun u _ => by split; exacts [growthR_nonneg _ _ _, le_rfl]

/-- All growth for a pair of corners. -/
def total3 (W : Win) : Three := ⟨sum3 W.g₀₁, sum3 W.g₀₂, sum3 W.g₁₂⟩

lemma growth_le (J : Job) (W : Win) (i : ℕ) (j : Fin 3) : growth J W i j ≤ (total3 W).real (2 ^ 20) j := by
  have h1 : growth J W i j ≤ ∑ u ∈ range 3, growthR (growths W) u j := sum_le_sum fun u _ => by split; exacts [le_rfl, growthR_nonneg _ _ _]
  refine h1.trans (le_of_eq ?_)
  have h2 : ∀ g : Three, ((sum3 g : ℕ) : ℝ) = g.a + (g.b + g.c) := fun g => by simp only [sum3, Nat.add_eq, Nat.cast_add]
  simp only [sum_range_succ, sum_range_zero, growthR]
  fin_cases j <;> simp [total3, Three.real, dig3, h2, growths] <;> ring

/-- The numbers of the disc `i` for the shape with weights `w`. -/
noncomputable def xAt (w : Fin 3 → ℝ) (m : ℕ) (D : Fin 3 → ℕ) (i : ℕ) : ℝ := mix w fun k => (discAt m (D k) i).X
noncomputable def yAt (w : Fin 3 → ℝ) (m : ℕ) (D : Fin 3 → ℕ) (i : ℕ) : ℝ := mix w fun k => (discAt m (D k) i).Y
noncomputable def rAt (w : Fin 3 → ℝ) (J : Job) (W : Win) (D : Fin 3 → ℕ) (i : ℕ) : ℝ := (mix w fun k => (discAt J.m (D k) i).R) + bump w (growth J W i)

variable {W : Win} {low : ℕ}

lemma rAt_nonneg (hw : IsWeight w) (J : Job) (W : Win) (D : Fin 3 → ℕ) (i : ℕ) : 0 ≤ rAt w J W D i :=
  add_nonneg (hw.le_mix fun k => (discAt J.m (D k) i).R_nonneg) (hw.bump_nonneg (growth_nonneg J W i))

/-- Two discs that touch in the list of contacts overlap. -/
lemma overlap_at (hw : IsWeight w) {a : Fin 3 → Param} {D : Fin 3 → ℕ} (hS : ∀ k, ShapeOK K J low (a k) (D k)) {i j : ℕ} (hi : i < J.m) (hj : j < J.m) (hb : J.all.testBit (place J.m (i + 3) (j + 3)) = true) :
    (xAt w J.m D i - xAt w J.m D j) ^ 2 + (yAt w J.m D i - yAt w J.m D j) ^ 2 ≤ (rAt w J W D i + rAt w J W D j) ^ 2 := by
  have h := hw.overlap (x := fun k => (discAt J.m (D k) i).X - (discAt J.m (D k) j).X) (y := fun k => (discAt J.m (D k) i).Y - (discAt J.m (D k) j).Y)
    (ρ := fun k => (discAt J.m (D k) i).R + (discAt J.m (D k) j).R) (fun k => add_nonneg (IDisc.R_nonneg _) (IDisc.R_nonneg _)) (fun k => by
      have h1 := (hS k).pair (i + 3) (j + 3) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hb
      have h2 : ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.2 h1
      push_cast at h2
      rw [S_cast ((hS k).sq _), S_cast ((hS k).sq _)] at h2
      simp only [discAt, IDisc.X, IDisc.Y, IDisc.R]
      linarith) (add_nonneg (hw.bump_nonneg (growth_nonneg J W i)) (hw.bump_nonneg (growth_nonneg J W j)))
  rw [mix_sub, mix_sub, mix_add] at h
  refine h.trans (le_of_eq ?_)
  unfold rAt; ring

/-- The numbers of a proposal are small. -/
structure Small (W : Win) : Prop where
  all : W.h + (sum3 W.ε + sum3 W.t) ≤ 2 ^ 60
  growth : max3 (total3 W).a (total3 W).b (total3 W).c ≤ 3 * W.h

/-- `ε` for the pairs of corners. -/
def errors (W : Win) : Fin 3 → ℕ := ![W.ε.a, W.ε.b, W.ε.c]

/-- A disc reaches its outer nodes. -/
lemma reach_at (hw : IsWeight w) {a : Fin 3 → Param} {D : Fin 3 → ℕ} {d : Fin 3 → Shape} (hlow : low ≤ 2 ^ 24) (hd : ∀ k, ShapeDigits K J (a k) (D k) (d k)) (hS : ∀ k, ShapeOK K J low (a k) (D k)) (hW : Small W)
    (hp : ∀ i, pairOK K J (need K (a 0) (a 1) (a 2)) low (errors W i) (growths W i) (a (fst i)) (a (snd i)) (d (fst i)) (d (snd i)) = true) (ha : ∀ i, apart K J (errors W i) (d (fst i)) (d (snd i)) = true)
    (hpq : K = .gap → mix w (fun k => (a k).P) ≤ mix w (fun k => (a k).Q) ^ 2) {u i : ℕ} (hu : u < 3) (hi : i < J.m) (hb : J.all.testBit (place J.m u (i + 3)) = true)
    (hc : i < J.k → J.core.testBit (place J.m u (i + 3)) = true) :
    Reach K (mix w fun k => (a k).P) (mix w fun k => (a k).Q) u (xAt w J.m D i) (yAt w J.m D i) (rAt w J W D i) := by
  have hv : IsDisc J.m (i + 3) := ⟨by omega, by omega⟩
  have hε : ∀ i, errors W i ≤ 2 ^ 60 := fun i => by
    have h1 : W.h + (W.ε.a + (W.ε.b + W.ε.c) + sum3 W.t) ≤ 2 ^ 60 := hW.all
    fin_cases i
    exacts [show W.ε.a ≤ _ by omega, show W.ε.b ≤ _ by omega, show W.ε.c ≤ _ by omega]
  have hg : ∀ i, sum3 (growths W i) ≤ 2 ^ 62 := fun i => by
    have h1 := le_max3' ![(total3 W).a, (total3 W).b, (total3 W).c] i
    have h2 := hW.growth
    have h3 := hW.all
    have h4 : sum3 (growths W i) = ![(total3 W).a, (total3 W).b, (total3 W).c] i := by fin_cases i <;> rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    rw [h4]; omega
  obtain ⟨n1, n2, n3, n4⟩ := need_le K (fun k => (hS k).p) (fun k => (hS k).q)
  have hP : PairOK K J low a D (errors W) (growths W) u (i + 3) :=
    ⟨fun j => pairOK_sound (hd _) (hd _) (hS _).p (hS _).q (hS _).p (hS _).q (growthAt_lt n1 n2 (hg j)) (fixAt_lt n3 n4 hlow (hε j) (hS _).p (hS _).q (hS _).p (hS _).q) (hp j) hu hv hb,
      fun j hc => apart_sound (hd _) (hd _) (hε j) (ha j) hv hc⟩
  refine grow_node hw hS hu hi hb hP hpq (hw.bump_le fun j => ?_) (hw.bump_nonneg (growth_nonneg J W i))
  have h1 : grows J u i := by
    by_cases h : i < J.k
    exacts [.inl ⟨hv, hc h⟩, .inr (by omega)]
  have h2 := single_le_sum (s := range 3) (f := fun u => if grows J u i then growthR (growths W) u j else 0) (fun u _ => by split; exacts [growthR_nonneg _ _ _, le_rfl]) (mem_range.2 hu)
  simp only [h1, ite_true] at h2
  exact h2

/-- A sum over the nodes is a sum over the discs. -/
lemma sum_nodes {n : ℕ} {f : ℕ → ℕ} (h : ∀ v < 3, f v = 0) : ∑ v ∈ range (n + 3), f v = ∑ i ∈ range n, f (i + 3) := by
  rw [sum_range_succ', sum_range_succ', sum_range_succ', h 0 (by norm_num), h (0 + 1) (by norm_num), h (0 + 1 + 1) (by norm_num)]; rfl

/-- **The areas of the discs of the core.** -/
lemma core_sound (hw : IsWeight w) {a : Fin 3 → Param} {D : Fin 3 → ℕ} {d : Fin 3 → Shape} (hk : J.k ≤ J.m) (hm : J.m ≤ 1024) (hd : ∀ k, ShapeDigits K J (a k) (D k) (d k)) (hW : Small W)
    (hs : sumsOK J W.h W.t (d 0) (d 1) (d 2) = true) : ∑ i ∈ range J.k, rAt w J W D i ^ 2 ≤ (coreForm J W (d 0) (d 1) (d 2)).val w := by
  set r : ℕ → Fin 3 → ℝ := fun i j => (discAt J.m (D j) i).R with hr
  set t : ℕ → ℝ := fun u => (dig3 W.t.a W.t.b W.t.c u : ℝ) / 2 ^ 20 with ht
  have hall : W.h + (sum3 W.ε + (W.t.a + (W.t.b + W.t.c))) ≤ 2 ^ 60 := hW.all
  have h1 := hw.sum_sq_le (k := J.k) (r := r) (γ := growthR (growths W)) (touch := fun u i => touches J u (i + 3)) (t := t) (h := (W.h : ℝ) / 2 ^ 20) (growthR_nonneg _)
    (fun i => by
      refine le_trans (hw.bump_le fun j => ?_) (bump_le_h hw hW.growth)
      refine le_trans (sum_le_sum fun u _ => ?_) (growth_le J W i j)
      by_cases h : touches J u (i + 3)
      · rw [ite_eq_left h, ite_eq_left (show grows J u i from .inl h)]
      · rw [ite_eq_right h]; split; exacts [growthR_nonneg _ _ _, le_rfl])
    (fun u hu j => by
      have h2 := sumsOK_sound hm (by omega) ⟨by omega, by omega, by omega⟩ hd hs hu j
      have h3 : ∑ i ∈ range J.k, (if touches J u (i + 3) then 2 * R J.m (D j) (i + 3) + W.h else 0) ≤ dig3 W.t.a W.t.b W.t.c u := by
        rw [← sum_nodes (f := fun v => if touches J u v then 2 * R J.m (D j) v + W.h else 0) fun v hv => ite_eq_right fun h => absurd h.1.1 (by omega)]
        exact (sum_le_sum_of_subset (range_subset_range.2 (by omega))).trans h2
      have h4 : ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.2 h3
      simp only [ht]
      rw [le_div_iff₀ (by positivity), sum_mul]
      refine le_trans (le_of_eq ?_) h4
      rw [Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : touches J u (i + 3)
      · simp only [h, ite_true, hr, discAt, IDisc.R]; push_cast; ring
      · simp [h])
  have h2 : ∑ i ∈ range J.k, rAt w J W D i ^ 2 = ∑ i ∈ range J.k, (mix w (r i) + bump w fun j => ∑ u ∈ range 3, if touches J u (i + 3) then growthR (growths W) u j else 0) ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    have h3 : growth J W i = fun j => ∑ u ∈ range 3, if touches J u (i + 3) then growthR (growths W) u j else 0 := by
      funext j
      refine sum_congr rfl fun u _ => if_congr ?_ rfl rfl
      have := mem_range.1 hi
      exact ⟨fun h => h.resolve_right (by omega), .inl⟩
    rw [rAt, h3]
  rw [h2]
  refine h1.trans (le_of_eq ?_)
  -- the sums of products of radii
  have dots : ∀ j l, ((dot J (d j) (d l) : ℕ) : ℝ) = (∑ i ∈ range J.k, r i j * r i l) * 2 ^ 40 := fun j l => by
    rw [dot_eq (hd j) (hd l) hk hm, sum_nodes fun v hv => by rw [show R J.m (D j) v = 0 from piece_zero _ _ _ fun h => absurd h.1 (by omega), zero_mul], Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [hr, discAt, IDisc.R]; push_cast; ring
  have areas : ∀ j, (((d j).area : ℕ) : ℝ) = (∑ i ∈ range J.k, r i j ^ 2) * 2 ^ 40 := fun j => by
    rw [(hd j).area, sum_nodes fun v hv => by rw [show R J.m (D j) v = 0 from piece_zero _ _ _ fun h => absurd h.1 (by omega), zero_mul], Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [hr, discAt, IDisc.R]; push_cast; ring
  have dots3 : ∀ g : Three, ((dot3 g W.t : ℕ) : ℝ) = g.a * W.t.a + (g.b * W.t.b + g.c * W.t.c) := fun g => by simp only [dot3, Nat.add_eq, Nat.mul_eq]; push_cast; ring
  have e1 : (fun j => ∑ i ∈ range J.k, r i j ^ 2) = (coreForm J W (d 0) (d 1) (d 2)).sq.real (2 ^ 40) := by
    funext j
    have := areas j
    fin_cases j <;> simp only [coreForm, Three.real] <;> simp at this ⊢ <;> rw [this] <;> ring
  have e2 : (fun j => ∑ i ∈ range J.k, cross (r i) j + ∑ u ∈ range 3, growthR (growths W) u j * t u) = (coreForm J W (d 0) (d 1) (d 2)).mid.real (2 ^ 40) := by
    have key : ∀ (j l : Fin 3) (g : Three), ((Nat.add (Nat.mul 2 (dot J (d j) (d l))) (dot3 g W.t) : ℕ) : ℝ) / 2 ^ 40 = ∑ i ∈ range J.k, 2 * (r i j * r i l) + (g.a / 2 ^ 20 * (W.t.a / 2 ^ 20) + g.b / 2 ^ 20 * (W.t.b / 2 ^ 20) + g.c / 2 ^ 20 * (W.t.c / 2 ^ 20)) := fun j l g => by
      rw [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, dots, dots3, ← mul_sum]; push_cast; ring
    funext j
    fin_cases j
    · refine Eq.trans ?_ (key 0 1 W.g₀₁).symm; simp [cross, sum_range_succ, growthR, growths, dig3, ht]
    · refine Eq.trans ?_ (key 0 2 W.g₀₂).symm; simp [cross, sum_range_succ, growthR, growths, dig3, ht]
    · refine Eq.trans ?_ (key 1 2 W.g₁₂).symm; simp [cross, sum_range_succ, growthR, growths, dig3, ht]
  rw [e1, e2]; rfl

lemma sum_list_range (f : ℕ → ℝ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- **One cell.** `lows`: the bounds for greedy with `k, k + 1, …` discs. -/
theorem win_sound {p q : ℝ} {v : Fin 3 → LVec} {emb : ℝ → ℝ → ℝ → Disc} {Q : List ℝ → Prop} {L : Leaf} {F : List Tree} {m : ℕ} (hF : Good L F m) (hm : m ≤ 1024) (hlow : low ≤ 2 ^ 24) (hV : Check.View K p q v emb)
    {a : Fin 3 → Param} {D : Fin 3 → ℕ} {d : Fin 3 → Shape} {lows : List (List Three)} (h : win K (job L F m) low ⟨a 0, a 1, a 2, lows⟩ W (d 0) (d 1) (d 2) = true)
    (hd : ∀ k, ShapeDigits K (job L F m) (a k) (D k) (d k)) (hS : ∀ k, ShapeOK K (job L F m) low (a k) (D k)) (hw : IsWeight w) (hp : p = mix w fun k => (a k).P) (hq : q = mix w fun k => (a k).Q)
    (hlows : ∀ i, ∀ l ∈ lows.getD i [], Check.LowOf Q (L.k + i) (mix w (l.real (2 ^ 40)))) : ∀ N, L.k ≤ N → N < L.k + lows.length → LosesIn v Q L N := by
  set J := job L F m with hJ
  have hJk : J.k = L.k := rfl
  have hJm : J.m = m := rfl
  cases lows with
  | nil => exact absurd h (by simp [win])
  | cons b rest =>
  simp only [win, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have hW : Small W := ⟨Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
  have hcore := core_sound hw (W := W) hF.le hm hd hW h4
  set E : ℕ → Disc := fun i => emb (xAt w J.m D i) (yAt w J.m D i) (rAt w J W D i) with hE
  have hEr : ∀ i, (E i).r = rAt w J W D i := fun i => hV.radius _ _ _
  have hr := rAt_nonneg hw J W D
  have hcon : ∀ e ∈ Check.contacts L F, Check.Hit v E e.1 (E e.2) := fun e he => by
    have hb := hF.all e he
    obtain ⟨hl1, hl2⟩ := hF.lt e he
    by_cases h3 : e.1 < 3
    · simp only [Check.Hit, h3, dite_eq_left]
      refine hV.reach _ h3 _ _ _ ?_
      rw [hp, hq]
      refine reach_at hw hlow hd hS hW (fun i => by fin_cases i; exacts [h5, h6, h7]) (fun i => by fin_cases i; exacts [h8, h9, h10]) (fun hK => by rw [← hp, ← hq]; exact hV.gap hK) h3 hl2 hb
        fun hk => hF.core _ (by omega) _ (by omega) hb
    · simp only [Check.Hit, h3, dite_eq_right, not_false_eq_true]
      exact hV.overlap _ _ _ _ _ _ (overlap_at hw hS (show e.1 - 3 < m by omega) hl2 (by rw [show e.1 - 3 + 3 = e.1 by omega]; exact hb))
  have hsum : ((List.range L.k).map fun i => (E i).r ^ 2).sum ≤ (coreForm J W (d 0) (d 1) (d 2)).val w := by
    refine le_trans (le_of_eq ?_) hcore
    simp only [hEr]
    exact sum_list_range _ _
  intro N hN hNn
  obtain ⟨i, rfl⟩ : ∃ i, N = L.k + i := ⟨N - L.k, by omega⟩
  match i with
  | 0 =>
    obtain ⟨l, hl, h12⟩ := anyBelow_sound hw h1
    obtain ⟨g, hg, hgN, h13⟩ := hlows 0 l hl
    refine Check.losesIn_of_contacts (τ := 0) (hF.fits (.inl rfl)) hV.curv (fun i => (hEr i).symm ▸ hr i) hcon le_rfl le_rfl le_rfl (fun h => absurd rfl h) hg hgN ?_
    rw [ite_eq_left (Nat.add_zero _)]; linarith
  | i + 1 =>
    obtain ⟨I, θ, g1, g2, g3, ⟨g4, g5, g6⟩, g7⟩ := moreOK_sound h11 i (by simp only [List.length_cons] at hNn; omega)
    rw [zero_add] at g3 g7
    have hFne : F ≠ [] := fun h => absurd (show J.often = 0 from hF.empty h) (by omega)
    obtain ⟨l, hl, h12⟩ := anyBelow_sound hw g7
    obtain ⟨g, hg, hgN, h13⟩ := hlows (i + 1) l (by simpa using hl)
    have hg2 : θ.a + (θ.b + θ.c) ≤ 2 ^ 60 := g2
    -- the radii are at most the mean with all growth
    have hmean : ∀ i, rAt w J W D i ≤ grown w (total3 W) ⟨radius (d 0) i, radius (d 1) i, radius (d 2) i⟩ := fun i => by
      refine add_le_add (le_of_eq (congrArg (mix w) (funext fun k => ?_))) (hw.bump_le (growth_le J W i))
      fin_cases k <;> simp [Three.real, radius_eq' (hd _), discAt, IDisc.R]
    have hθ : ∀ i, Sub (disc i) (J.often ||| Nat.xor J.once (fold Nat.xor disc I)) → (⟨radius (d 0) i, radius (d 1) i, radius (d 2) i⟩ : Three).Le θ := fun i hi =>
      ⟨upTo_sound' (hd 0) (by omega) g4 hi, upTo_sound' (hd 1) (by omega) g5 hi, upTo_sound' (hd 2) (by omega) g6 hi⟩
    have hfaces := faces_le hw (g := total3 W) (h := W.h) hW.growth (d₀ := d 0) (d₁ := d 1) (d₂ := d 2) (I := I) (hF.trees hFne).2.2 (ρ := rAt w J W D) hr (fun i _ => hmean i)
      (fun i hi => by
        by_cases h : i ∈ I
        exacts [.inl h, .inr (hθ i (sub_rest (.inr ⟨hF.once i hi, h⟩)))]) (N := i + 1) (by omega) (coreForm J W (d 0) (d 1) (d 2))
    refine Check.losesIn_of_contacts (n := L.k + (i + 1)) (τ := grown w (total3 W) θ ^ 2) (hF.fits (.inr hFne)) hV.curv (fun i => (hEr i).symm ▸ hr i) hcon hN le_rfl (sq_nonneg _)
      (fun _ i hi => by rw [hEr]; exact pow_le_pow_left₀ (hr i) ((hmean i).trans (grown_mono hw _ (hθ i (sub_rest (.inl (hF.often i hi)))))) 2) hg hgN ?_
    rw [ite_eq_right (by omega), show L.k + (i + 1) - L.k = i + 1 by omega]
    simp only [hEr] at hsum ⊢
    refine lt_of_le_of_lt (add_le_add hsum le_rfl) (lt_of_le_of_lt hfaces (lt_of_lt_of_le h12 h13))

end Packed

end Cores

end Malfatti
