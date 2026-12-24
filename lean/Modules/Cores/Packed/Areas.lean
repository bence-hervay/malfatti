import Modules.Cores.Packed.Grow
import Modules.Cores.WinSound

/-!
# Areas in a cell

The area of the discs is a quadratic form in the weights. `sum_sq_le`: the discs of the core, `below_sound`: a form that is smaller than the bounds for greedy, `discs_sound`: the discs in the faces.
-/

namespace Malfatti

namespace Cores

open Finset

/-- The quadratic form with the numbers `s` for the squares and `e` for the products of the weights. -/
def quad (w s e : Fin 3 → ℝ) : ℝ := w 0 ^ 2 * s 0 + w 1 ^ 2 * s 1 + w 2 ^ 2 * s 2 + bump w e

/-- The products `2 r_k r_l` for the pairs of corners. -/
def cross (r : Fin 3 → ℝ) : Fin 3 → ℝ := ![2 * (r 0 * r 1), 2 * (r 0 * r 2), 2 * (r 1 * r 2)]

lemma mix_sq_quad (w r : Fin 3 → ℝ) : mix w r ^ 2 = quad w (fun k => r k ^ 2) (cross r) := by
  simp only [mix, quad, bump, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma quad_add (w s s' e e' : Fin 3 → ℝ) : quad w s e + quad w s' e' = quad w (fun k => s k + s' k) (fun i => e i + e' i) := by simp only [quad, bump]; ring

lemma quad_smul (w s e : Fin 3 → ℝ) (c : ℝ) : c * quad w s e = quad w (fun k => c * s k) (fun i => c * e i) := by simp only [quad, bump]; ring

variable {w : Fin 3 → ℝ}

/-- The square of a radius with growth `e`; `t` is at least twice the radius plus the bump. -/
lemma IsWeight.sq_le_quad (hw : IsWeight w) {r e : Fin 3 → ℝ} {t h : ℝ} (he : ∀ i, 0 ≤ e i) (heh : bump w e ≤ h) (ht : ∀ k, 2 * r k + h ≤ t) :
    (mix w r + bump w e) ^ 2 ≤ quad w (fun k => r k ^ 2) fun i => cross r i + e i * t := by
  have h1 := hw.bump_nonneg he
  have h2 : 2 * mix w r + h ≤ t := by
    have := hw.mix_le_const (x := fun k => 2 * r k + h) ht
    rwa [mix_add, mix_smul, hw.mix_const] at this
  have h3 : (quad w (fun k => r k ^ 2) fun i => cross r i + e i * t) = mix w r ^ 2 + bump w e * t := by rw [mix_sq_quad]; simp only [quad, bump]; ring
  rw [h3]; nlinarith

/-- A form is smaller than a mean if it is smaller at the corners and for the pairs of corners. -/
lemma IsWeight.quad_lt (hw : IsWeight w) {s e l : Fin 3 → ℝ} (hs : ∀ k, s k < l k)
    (h : (e 0 ≤ l 0 + l 1 ∧ e 1 ≤ l 0 + l 2 ∧ e 2 ≤ l 1 + l 2) ∨ ∃ c, 0 ≤ c ∧ (e 0 ≤ s 0 + s 1 + c ∧ e 1 ≤ s 0 + s 2 + c ∧ e 2 ≤ s 1 + s 2 + c) ∧ ∀ k, c < 3 * (l k - s k)) : quad w s e < mix w l := by
  have h1 := hw.covers (s := fun k => l k - s k) (e := ![e 0 - (s 0 + s 1), e 1 - (s 0 + s 2), e 2 - (s 1 + s 2)]) (fun k => sub_pos.2 (hs k)) (by
    rcases h with ⟨h0, h1, h2⟩ | ⟨c, hc, ⟨h0, h1, h2⟩, h3⟩
    · left; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; exact ⟨by linarith, by linarith, by linarith⟩
    · right; refine ⟨c, hc, fun i => ?_, h3⟩
      fin_cases i <;> simp <;> linarith)
  have h2 : quad w s e = mix w s + bump w ![e 0 - (s 0 + s 1), e 1 - (s 0 + s 2), e 2 - (s 1 + s 2)] := by
    have : w 2 = 1 - w 0 - w 1 := by linarith [hw.sum]
    simp only [quad, mix, bump, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, this]; ring
  rw [mix_sub] at h1
  linarith

/-- **The discs of the core.** The disc `i` is mean plus growth; its growth is the sum of the `γ u` over the outer nodes `u` that it touches. `t u` is large enough for the discs at `u`. -/
lemma IsWeight.sum_sq_le (hw : IsWeight w) {k : ℕ} {r : ℕ → Fin 3 → ℝ} {γ : ℕ → Fin 3 → ℝ} {touch : ℕ → ℕ → Prop} [∀ u i, Decidable (touch u i)] {t : ℕ → ℝ} {h : ℝ} (hγ : ∀ u i, 0 ≤ γ u i)
    (hh : ∀ i, bump w (fun j => ∑ u ∈ range 3, if touch u i then γ u j else 0) ≤ h) (ht : ∀ u < 3, ∀ j, ∑ i ∈ range k, (if touch u i then 2 * r i j + h else 0) ≤ t u) :
    ∑ i ∈ range k, (mix w (r i) + bump w fun j => ∑ u ∈ range 3, if touch u i then γ u j else 0) ^ 2
      ≤ quad w (fun j => ∑ i ∈ range k, r i j ^ 2) fun j => ∑ i ∈ range k, cross (r i) j + ∑ u ∈ range 3, γ u j * t u := by
  set G : ℕ → ℝ := fun i => bump w fun j => ∑ u ∈ range 3, if touch u i then γ u j else 0 with hG
  have hb : ∀ u, 0 ≤ bump w (γ u) := fun u => hw.bump_nonneg (hγ u)
  have hG' : ∀ i, G i = ∑ u ∈ range 3, if touch u i then bump w (γ u) else 0 := fun i => by
    simp only [hG, sum_range_succ, sum_range_zero, bump]
    split_ifs <;> ring
  have hG0 : ∀ i, 0 ≤ G i := fun i => by rw [hG' i]; exact sum_nonneg fun u _ => by split; exacts [hb u, le_rfl]
  -- one disc
  have h1 : ∀ i, (mix w (r i) + G i) ^ 2 ≤ mix w (r i) ^ 2 + G i * (2 * mix w (r i) + h) := fun i => by nlinarith [hh i, hG0 i]
  -- all growth, by nodes
  have h2 : ∑ i ∈ range k, G i * (2 * mix w (r i) + h) ≤ ∑ u ∈ range 3, bump w (γ u) * t u := by
    have : ∑ i ∈ range k, G i * (2 * mix w (r i) + h) = ∑ u ∈ range 3, bump w (γ u) * ∑ i ∈ range k, if touch u i then 2 * mix w (r i) + h else 0 := by
      simp only [hG', sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by split <;> ring
    rw [this]
    refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hb u)
    have h3 := hw.mix_le_const (ht u (mem_range.1 hu))
    refine le_trans (le_of_eq ?_) h3
    clear * - hw
    induction k with
    | zero => simp [mix]
    | succ k ih =>
      rw [sum_range_succ, ih]
      have : (fun j => ∑ i ∈ range (k + 1), if touch u i then 2 * r i j + h else 0) = fun j => (∑ i ∈ range k, if touch u i then 2 * r i j + h else 0) + if touch u k then 2 * r k j + h else 0 := by
        funext j; rw [sum_range_succ]
      rw [this, mix_add]
      congr 1
      split
      · rw [mix_add, mix_smul, hw.mix_const]
      · rw [hw.mix_const]
  have h4 : ∑ i ∈ range k, mix w (r i) ^ 2 = quad w (fun j => ∑ i ∈ range k, r i j ^ 2) fun j => ∑ i ∈ range k, cross (r i) j := by
    clear * -
    induction k with
    | zero => simp [quad, bump]
    | succ k ih => rw [sum_range_succ, ih, mix_sq_quad, quad_add]; simp only [sum_range_succ]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib, h4]
  refine (add_le_add le_rfl h2).trans (le_of_eq ?_)
  simp only [quad, bump, sum_range_succ, sum_range_zero]; ring

namespace Packed

open Check (Three)

/-- The value of a form, in real numbers. -/
noncomputable def Form.val (w : Fin 3 → ℝ) (f : Form) : ℝ := quad w (f.sq.real (2 ^ 40)) (f.mid.real (2 ^ 40))

lemma Form.val_add (f g : Form) : (f.add g).val w = f.val w + g.val w := by
  simp only [Form.val, Form.add, add3, quad, bump, Three.real, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.add_eq]; push_cast; ring

lemma min3_mem (a b c : ℕ) : min3 a b c = a ∨ min3 a b c = b ∨ min3 a b c = c := by
  have h : ∀ a b, min2 a b = a ∨ min2 a b = b := fun a b => by unfold min2; cases Nat.ble a b; exacts [.inr rfl, .inl rfl]
  rcases h a (min2 b c) with h1 | h1
  · exact .inl h1
  · rcases h b c with h2 | h2
    · exact .inr (.inl (h1.trans h2))
    · exact .inr (.inr (h1.trans h2))

lemma blt_iff {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

/-- **Comparison with greedy.** -/
lemma below_sound (hw : IsWeight w) {f : Form} {l : Three} (h : below f l = true) : f.val w < mix w (l.real (2 ^ 40)) := by
  simp only [below, Bool.and_eq_true, Bool.or_eq_true, Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have a0 : f.sq.a < l.a := by have := blt_iff h0; omega
  have a1 : f.sq.b < l.b := by have := blt_iff h1; omega
  have a2 : f.sq.c < l.c := by have := blt_iff h2; omega
  have b0 : (f.sq.a : ℝ) < l.a := by exact_mod_cast a0
  have b1 : (f.sq.b : ℝ) < l.b := by exact_mod_cast a1
  have b2 : (f.sq.c : ℝ) < l.c := by exact_mod_cast a2
  refine hw.quad_lt (fun k => ?_) ?_
  · fin_cases k
    exacts [div_lt_div_of_pos_right b0 (by positivity), div_lt_div_of_pos_right b1 (by positivity), div_lt_div_of_pos_right b2 (by positivity)]
  · simp only [Three.real, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases h3 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · left
      have c0 : (f.mid.a : ℝ) ≤ l.a + l.b := by exact_mod_cast Nat.le_of_ble_eq_true h3
      have c1 : (f.mid.b : ℝ) ≤ l.a + l.c := by exact_mod_cast Nat.le_of_ble_eq_true h4
      have c2 : (f.mid.c : ℝ) ≤ l.b + l.c := by exact_mod_cast Nat.le_of_ble_eq_true h5
      simp only [← add_div]
      exact ⟨by gcongr, by gcongr, by gcongr⟩
    · right
      have h3 := blt_iff h3
      have h4 := blt_iff h4
      have h5 := blt_iff h5
      have hu := min3_le' ![l.a - f.sq.a, l.b - f.sq.b, l.c - f.sq.c]
      have u0 := hu 0
      have u1 := hu 1
      have u2 := hu 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at u0 u1 u2
      set u := min3 (l.a - f.sq.a) (l.b - f.sq.b) (l.c - f.sq.c)
      have hu1 : 1 ≤ u := by rcases min3_mem (l.a - f.sq.a) (l.b - f.sq.b) (l.c - f.sq.c) with h | h | h <;> omega
      have g : ∀ {x y z : ℕ}, x < y + z + 3 * u → (x : ℝ) / 2 ^ 40 ≤ y / 2 ^ 40 + z / 2 ^ 40 + ((3 * u - 1 : ℕ) : ℝ) / 2 ^ 40 := fun {x y z} h => by
        have : (x : ℝ) ≤ ((y + z + (3 * u - 1) : ℕ) : ℝ) := by exact_mod_cast (show x ≤ y + z + (3 * u - 1) by omega)
        push_cast at this
        rw [← add_div, ← add_div]; gcongr
      have g' : ∀ {x y : ℕ}, u ≤ x - y → ((3 * u - 1 : ℕ) : ℝ) / 2 ^ 40 < 3 * ((x : ℝ) / 2 ^ 40 - y / 2 ^ 40) := fun {x y} h => by
        have : ((3 * u - 1 + 3 * y : ℕ) : ℝ) < ((3 * x : ℕ) : ℝ) := by exact_mod_cast (show 3 * u - 1 + 3 * y < 3 * x by omega)
        rw [Nat.cast_add] at this
        push_cast at this
        rw [← sub_div, ← mul_div_assoc]; gcongr; linarith
      refine ⟨((3 * u - 1 : ℕ) : ℝ) / 2 ^ 40, by positivity, ⟨g h3, g h4, g h5⟩, fun k => ?_⟩
      fin_cases k
      exacts [g' u0, g' u1, g' u2]

lemma anyBelow_sound (hw : IsWeight w) {f : Form} : ∀ {b : List Three}, anyBelow f b = true → ∃ l ∈ b, f.val w < mix w (l.real (2 ^ 40))
  | [], h => absurd h (by simp [anyBelow])
  | l :: b, h => by
    simp only [anyBelow, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨l, by simp, below_sound hw h⟩
    · obtain ⟨l', hl', h⟩ := anyBelow_sound hw h
      exact ⟨l', by simp [hl'], h⟩

/-! ### Discs with growth `g` -/

/-- The mean of the radii `v` at the corners, with growth `g`. -/
noncomputable def grown (w : Fin 3 → ℝ) (g v : Three) : ℝ := mix w (v.real (2 ^ 20)) + bump w (g.real (2 ^ 20))

lemma Three.real_cast (x : Three) (u : ℝ) : x.real u 0 = x.a / u ∧ x.real u 1 = x.b / u ∧ x.real u 2 = x.c / u := ⟨rfl, rfl, rfl⟩

/-- `h` is large enough for the growth `g`. -/
lemma bump_le_h (hw : IsWeight w) {g : Three} {h : ℕ} (hh : max3 g.a g.b g.c ≤ 3 * h) : bump w (g.real (2 ^ 20)) ≤ (h : ℝ) / 2 ^ 20 := by
  have h1 := le_max3' ![g.a, g.b, g.c]
  have h2 : ∀ x : ℕ, x ≤ max3 g.a g.b g.c → (x : ℝ) / 2 ^ 20 ≤ 3 * h / 2 ^ 20 := fun x hx => by
    have : (x : ℝ) ≤ ((3 * h : ℕ) : ℝ) := by exact_mod_cast hx.trans hh
    push_cast at this; gcongr
  have := hw.bump_le_third (e := g.real (2 ^ 20)) (c := 3 * h / 2 ^ 20) (by positivity) fun i => by fin_cases i; exacts [h2 _ (h1 0), h2 _ (h1 1), h2 _ (h1 2)]
  linarith

/-- The area of `c` discs with the radii `v`. -/
lemma discForm_sound (hw : IsWeight w) {g : Three} {h : ℕ} (hh : max3 g.a g.b g.c ≤ 3 * h) (c : ℕ) (v : Three) : c * grown w g v ^ 2 ≤ (discForm c g h v).val w := by
  set t := 2 * max3 v.a v.b v.c + h with ht
  have h1 := le_max3' ![v.a, v.b, v.c]
  have h2 : ∀ x : ℕ, x ≤ max3 v.a v.b v.c → 2 * ((x : ℝ) / 2 ^ 20) + (h : ℝ) / 2 ^ 20 ≤ (t : ℝ) / 2 ^ 20 := fun x hx => by
    have : ((2 * x + h : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 * x + h ≤ t by omega)
    push_cast at this
    rw [← mul_div_assoc, ← add_div]; gcongr
  have h3 := hw.sq_le_quad (r := v.real (2 ^ 20)) (e := g.real (2 ^ 20)) (t := (t : ℝ) / 2 ^ 20) (h := (h : ℝ) / 2 ^ 20) (fun i => Check.Three.real_nonneg _ (by positivity) i) (bump_le_h hw hh)
    (fun k => by fin_cases k; exacts [h2 _ (h1 0), h2 _ (h1 1), h2 _ (h1 2)])
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) c)
  refine h4.trans (le_of_eq ?_)
  have e : discForm c g h v = ⟨⟨c * (v.a * v.a), c * (v.b * v.b), c * (v.c * v.c)⟩, ⟨c * (2 * (v.a * v.b) + g.a * t), c * (2 * (v.a * v.c) + g.b * t), c * (2 * (v.b * v.c) + g.c * t)⟩⟩ := rfl
  rw [e]
  simp only [Form.val, quad, bump, cross, Three.real, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

/-- The radii of the disc `i` at the corners, at least `θ`. -/
def atLeast (θ : Three) (d₀ d₁ d₂ : Shape) (i : ℕ) : Three := ⟨max2 θ.a (radius d₀ i), max2 θ.b (radius d₁ i), max2 θ.c (radius d₂ i)⟩

/-- The discs `I` with radii at least `θ`. -/
lemma discs_sound (hw : IsWeight w) {g θ : Three} {h : ℕ} (hh : max3 g.a g.b g.c ≤ 3 * h) (d₀ d₁ d₂ : Shape) :
    ∀ (I : List ℕ) (f : Form), f.val w + (I.map fun i => grown w g (atLeast θ d₀ d₁ d₂ i) ^ 2).sum ≤ (discs g h θ d₀ d₁ d₂ I f).val w
  | [], f => by simp [discs]
  | i :: I, f => by
    refine le_trans ?_ (discs_sound hw hh d₀ d₁ d₂ I _)
    rw [Form.val_add, List.map_cons, List.sum_cons]
    have := discForm_sound hw hh 1 (atLeast θ d₀ d₁ d₂ i)
    rw [Nat.cast_one, one_mul] at this
    have e : discForm 1 g h (atLeast θ d₀ d₁ d₂ i) = discForm 1 g h ⟨max2 θ.a (radius d₀ i), max2 θ.b (radius d₁ i), max2 θ.c (radius d₂ i)⟩ := rfl
    rw [e] at this
    linarith

lemma grown_nonneg (hw : IsWeight w) (g v : Three) : 0 ≤ grown w g v :=
  add_nonneg (hw.le_mix fun k => Check.Three.real_nonneg _ (by positivity) k) (hw.bump_nonneg fun k => Check.Three.real_nonneg _ (by positivity) k)

lemma grown_mono (hw : IsWeight w) (g : Three) {u v : Three} (h : u.Le v) : grown w g u ≤ grown w g v :=
  add_le_add (hw.mix_le fun k => Check.Three.real_le h (by positivity) k) le_rfl

lemma le_atLeast (θ : Three) (d₀ d₁ d₂ : Shape) (i : ℕ) : θ.Le (atLeast θ d₀ d₁ d₂ i) ∧ (⟨radius d₀ i, radius d₁ i, radius d₂ i⟩ : Three).Le (atLeast θ d₀ d₁ d₂ i) :=
  ⟨⟨(max2_le _ _).1, (max2_le _ _).1, (max2_le _ _).1⟩, ⟨(max2_le _ _).2, (max2_le _ _).2, (max2_le _ _).2⟩⟩

/-- **The discs in the faces.** `ρ i` is the radius of the disc `i`, at most the mean with growth. The discs that are not in `I` have radii of at most `θ` at the corners. -/
lemma faces_le (hw : IsWeight w) {g θ : Three} {h : ℕ} (hh : max3 g.a g.b g.c ≤ 3 * h) {d₀ d₁ d₂ : Shape} {I inner : List ℕ} (hn : inner.Nodup) {ρ : ℕ → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i)
    (hρ : ∀ i ∈ inner, ρ i ≤ grown w g ⟨radius d₀ i, radius d₁ i, radius d₂ i⟩) (hI : ∀ i ∈ inner, i ∈ I ∨ (⟨radius d₀ i, radius d₁ i, radius d₂ i⟩ : Three).Le θ) {N : ℕ} (hN : I.length ≤ N) (f : Form) :
    f.val w + (N * grown w g θ ^ 2 + (inner.map fun i => max 0 (ρ i ^ 2 - grown w g θ ^ 2)).sum) ≤ (discs g h θ d₀ d₁ d₂ I (f.add (discForm (N - I.length) g h θ))).val w := by
  set τ := grown w g θ ^ 2 with hτ
  have hv : ∀ i, τ ≤ grown w g (atLeast θ d₀ d₁ d₂ i) ^ 2 := fun i => pow_le_pow_left₀ (grown_nonneg hw g θ) (grown_mono hw g (le_atLeast θ d₀ d₁ d₂ i).1) 2
  have h1 : (inner.map fun i => max 0 (ρ i ^ 2 - τ)).sum ≤ (I.map fun i => grown w g (atLeast θ d₀ d₁ d₂ i) ^ 2 - τ).sum := by
    -- the discs that are not in `I` give nothing
    have h2 : (inner.map fun i => max 0 (ρ i ^ 2 - τ)).sum ≤ ((inner.filter (· ∈ I)).map fun i => grown w g (atLeast θ d₀ d₁ d₂ i) ^ 2 - τ).sum := by
      clear hn
      induction inner with
      | nil => simp
      | cons i l ih =>
        have ih := ih (fun j hj => hρ j (by simp [hj])) fun j hj => hI j (by simp [hj])
        have h3 := hρ i (by simp)
        rw [List.map_cons, List.sum_cons]
        by_cases hi : i ∈ I
        · rw [List.filter_cons_of_pos (by simpa using hi), List.map_cons, List.sum_cons]
          refine add_le_add (max_le (sub_nonneg.2 (hv i)) (sub_le_sub_right (pow_le_pow_left₀ (hρ0 i) (h3.trans (grown_mono hw g (le_atLeast θ d₀ d₁ d₂ i).2)) 2) _)) ih
        · rw [List.filter_cons_of_neg (by simpa using hi)]
          have h4 := grown_mono hw g ((hI i (by simp)).resolve_left hi)
          have h5 : ρ i ^ 2 ≤ τ := pow_le_pow_left₀ (hρ0 i) (h3.trans h4) 2
          rw [max_eq_left (by linarith), zero_add]; exact ih
    refine h2.trans ?_
    have h3 : (inner.filter (· ∈ I)).Subperm I := (hn.filter _).subperm fun i hi => by simpa using (List.mem_filter.1 hi).2
    obtain ⟨l, hl, hs⟩ := h3
    rw [← (hl.map fun i => grown w g (atLeast θ d₀ d₁ d₂ i) ^ 2 - τ).sum_eq]
    exact (hs.map fun i => grown w g (atLeast θ d₀ d₁ d₂ i) ^ 2 - τ).sum_le_sum fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact sub_nonneg.2 (hv i)
  have h4 : (I.map fun i => grown w g (atLeast θ d₀ d₁ d₂ i) ^ 2 - τ).sum = (I.map fun i => grown w g (atLeast θ d₀ d₁ d₂ i) ^ 2).sum - I.length * τ := by
    clear * -
    induction I with
    | nil => simp
    | cons i l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]; push_cast; ring
  refine le_trans ?_ (discs_sound hw hh d₀ d₁ d₂ I _)
  rw [Form.val_add]
  have h5 := discForm_sound hw hh (N - I.length) θ
  rw [Nat.cast_sub hN] at h5
  linarith

end Packed

end Cores

end Malfatti
