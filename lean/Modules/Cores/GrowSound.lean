import Modules.Cores.ShapeSound

/-!
# The growth of the discs is enough

`grow_sound`: three discs reach a node at the corners of a cell. For a shape in between, the mean of the discs reaches it, if the radius is larger by the bump of `grow`. Every node is a case of `IsWeight.node_le`.
-/

namespace Malfatti

namespace Cores

namespace Check

variable {w : Fin 3 → ℝ}

/-! ### Sides -/

lemma min3_le (a b c : ℕ) : Nat.min a (Nat.min b c) ≤ a ∧ Nat.min a (Nat.min b c) ≤ b ∧ Nat.min a (Nat.min b c) ≤ c :=
  ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans (Nat.min_le_left _ _), (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)⟩

lemma le_max3 (a b c : ℕ) : a ≤ Nat.max a (Nat.max b c) ∧ b ≤ Nat.max a (Nat.max b c) ∧ c ≤ Nat.max a (Nat.max b c) :=
  ⟨Nat.le_max_left _ _, (Nat.le_max_left _ _).trans (Nat.le_max_right _ _), (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)⟩

lemma le_sub_cast (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases Nat.le_total a b with h | h
  · have : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith
  · push_cast [Nat.cast_sub h]; exact le_rfl

/-- Both sides at once: `s = -1` on the right, `s = 1` on the left. `q` are the coordinates of the shapes at the corners. -/
lemma side_sound (hw : IsWeight w) {q x y r e : Fin 3 → ℝ} {s c m g : ℝ} (h : ∀ k, q k ^ 2 * (y k - r k) + s * (2 * q k * x k) - (r k + y k - 2) ≤ 0)
    (hm : ∀ k, r k - y k ≤ m) (hc : ∀ k, c ≤ 1 + q k ^ 2) (hq : ∀ k, 0 ≤ q k) (hc1 : 1 ≤ c)
    (he : ∀ i, -(cov (fun k => q k ^ 2) (fun k => y k - r k) i + cov q (fun k => s * (2 * x k)) i) + cov q q i * m ≤ c * e i)
    (hg : bump w e ≤ g) (hg0 : 0 ≤ g) :
    mix w q ^ 2 * (mix w y - (mix w r + g)) + s * (2 * mix w q * mix w x) - (mix w r + g + mix w y - 2) ≤ 0 := by
  have h1 := hw.node_le (p := q) (q := fun _ => 0) (A := fun k => y k - r k) (B := fun _ => 0) (C := fun k => s * (2 * x k)) (D := fun k => 2 - r k - y k) (σ := fun _ => 0) (e := e)
    (α := 0) (β := 0) (c := c) (m := m) (κ := 0) (fun k => by have := h k; linarith) (by simp) (by simp)
    (by
      have := hw.le_mix (x := fun k => y k - r k) (c := -m) fun k => by have := hm k; linarith
      simpa using this)
    (fun i => by
      have := he i
      have h0 : cov (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) i = 0 := by fin_cases i <;> simp
      rw [h0]; simpa using this)
  have e1 : mix w (fun k => y k - r k) = mix w y - mix w r := mix_sub w y r
  have e2 : mix w (fun k => s * (2 * x k)) = s * (2 * mix w x) := by unfold mix; ring
  have e3 : mix w (fun k => 2 - r k - y k) = 2 - mix w r - mix w y := by
    rw [mix_sub, mix_sub, hw.mix_const]
  have e4 : mix w (fun _ : Fin 3 => (0 : ℝ)) = 0 := hw.mix_const 0
  rw [e1, e2, e3, e4] at h1
  -- the smallest coordinate
  have h2 : c ≤ 1 + mix w q ^ 2 := by
    have h3 : c - 1 ≤ mix w q ^ 2 := by
      have := hw.polar_le (c := c - 1) (fun k l => q k * q l) fun k l => by
        have hk := hc k
        have hl := hc l
        have : 0 ≤ c - 1 := by linarith
        refine le_of_sq_le_sq ?_ (mul_nonneg (hq k) (hq l))
        nlinarith [mul_le_mul (show c - 1 ≤ q k ^ 2 by linarith) (show c - 1 ≤ q l ^ 2 by linarith) this (sq_nonneg _)]
      have e : (mix w fun k => mix w fun l => q k * q l) = mix w q ^ 2 := by simp only [mix]; ring
      rwa [e] at this
    linarith
  have h3 : c * bump w e ≤ c * g := mul_le_mul_of_nonneg_left hg (by linarith)
  nlinarith

/-- `growSides` for the side on the right. -/
lemma right_sound (hw : IsWeight w) {a₀ a₁ a₂ : Param} {d₀ d₁ d₂ : IDisc} {g : ℝ}
    (h₀ : a₀.Q ^ 2 * (d₀.Y - d₀.R) - 2 * a₀.Q * d₀.X - (d₀.R + d₀.Y - 2) ≤ 0) (h₁ : a₁.Q ^ 2 * (d₁.Y - d₁.R) - 2 * a₁.Q * d₁.X - (d₁.R + d₁.Y - 2) ≤ 0)
    (h₂ : a₂.Q ^ 2 * (d₂.Y - d₂.R) - 2 * a₂.Q * d₂.X - (d₂.R + d₂.Y - 2) ≤ 0)
    (hg : bump w ((growSides bendRight a₀.q a₁.q a₂.q d₀ d₁ d₂).real (2 ^ 20)) ≤ g) (hg0 : 0 ≤ g) :
    mix w ![a₀.Q, a₁.Q, a₂.Q] ^ 2 * (mix w ![d₀.Y, d₁.Y, d₂.Y] - (mix w ![d₀.R, d₁.R, d₂.R] + g)) - 2 * mix w ![a₀.Q, a₁.Q, a₂.Q] * mix w ![d₀.X, d₁.X, d₂.X]
      - (mix w ![d₀.R, d₁.R, d₂.R] + g + mix w ![d₀.Y, d₁.Y, d₂.Y] - 2) ≤ 0 := by
  set qm := Nat.min a₀.q (Nat.min a₁.q a₂.q) with hqm
  set m := Nat.max (d₀.r + 0x400000 - d₀.y) (Nat.max (d₁.r + 0x400000 - d₁.y) (d₂.r + 0x400000 - d₂.y)) with hm
  have hq := min3_le a₀.q a₁.q a₂.q
  have hmm := le_max3 (d₀.r + 0x400000 - d₀.y) (d₁.r + 0x400000 - d₁.y) (d₂.r + 0x400000 - d₂.y)
  rw [← hqm] at hq
  rw [← hm] at hmm
  have hc : 0 < 0x100000000 + qm * qm := by omega
  have mb : ∀ d : IDisc, d.r + 0x400000 - d.y ≤ m → d.R - d.Y ≤ (m : ℝ) / 2 ^ 20 := fun d h => by
    have h1 : ((d.r + 0x400000 : ℕ) : ℝ) - d.y ≤ m := (le_sub_cast _ _).trans (by exact_mod_cast h)
    push_cast at h1; rw [r_cast, y_cast] at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  have qb : ∀ a : Param, qm ≤ a.q → ((0x100000000 + qm * qm : ℕ) : ℝ) / 2 ^ 32 ≤ 1 + a.Q ^ 2 := fun a h => by
    have h1 : (qm : ℝ) ≤ a.q := by exact_mod_cast h
    have h2 : (qm : ℝ) * qm ≤ a.q * a.q := mul_self_le_mul_self (by positivity) h1
    rw [q_cast] at h2
    push_cast; rw [div_le_iff₀ (by positivity)]; linarith
  have := side_sound hw (q := ![a₀.Q, a₁.Q, a₂.Q]) (x := ![d₀.X, d₁.X, d₂.X]) (y := ![d₀.Y, d₁.Y, d₂.Y]) (r := ![d₀.R, d₁.R, d₂.R])
    (e := (growSides bendRight a₀.q a₁.q a₂.q d₀ d₁ d₂).real (2 ^ 20)) (s := -1) (c := ((0x100000000 + qm * qm : ℕ) : ℝ) / 2 ^ 32) (m := m / 2 ^ 20) (g := g)
    (fun k => by fin_cases k <;> simp <;> linarith)
    (fun k => by fin_cases k; exacts [mb d₀ hmm.1, mb d₁ hmm.2.1, mb d₂ hmm.2.2])
    (fun k => by fin_cases k; exacts [qb a₀ hq.1, qb a₁ hq.2.1, qb a₂ hq.2.2])
    (fun k => by fin_cases k; exacts [a₀.Q_nonneg, a₁.Q_nonneg, a₂.Q_nonneg])
    (by rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith [mul_self_nonneg (qm : ℝ)])
    (fun i => by
      have key : ∀ (a a' : Param) (d d' : IDisc), -((a.Q ^ 2 - a'.Q ^ 2) * ((d.Y - d.R) - (d'.Y - d'.R)) + (a.Q - a'.Q) * (-1 * (2 * d.X) - -1 * (2 * d'.X))) + (a.Q - a'.Q) * (a.Q - a'.Q) * (m / 2 ^ 20)
          ≤ ((0x100000000 + qm * qm : ℕ) : ℝ) / 2 ^ 32 * ((growSide bendRight (0x100000000 + qm * qm) m a.q a'.q d d' : ℝ) / 2 ^ 20) := fun a a' d d' => by
        have h := growSide_right (m := m) (q := a.q) (q' := a'.q) (d := d) (d' := d') hc
        simp only [r_cast, x_cast, y_cast, q_cast] at h
        rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
        linarith
      fin_cases i
      · exact key a₀ a₁ d₀ d₁
      · exact key a₀ a₂ d₀ d₂
      · exact key a₁ a₂ d₁ d₂)
    hg hg0
  linarith

/-- `growSides` for the side on the left. -/
lemma left_sound (hw : IsWeight w) {a₀ a₁ a₂ : Param} {d₀ d₁ d₂ : IDisc} {g : ℝ}
    (h₀ : a₀.P ^ 2 * (d₀.Y - d₀.R) + 2 * a₀.P * d₀.X - (d₀.R + d₀.Y - 2) ≤ 0) (h₁ : a₁.P ^ 2 * (d₁.Y - d₁.R) + 2 * a₁.P * d₁.X - (d₁.R + d₁.Y - 2) ≤ 0)
    (h₂ : a₂.P ^ 2 * (d₂.Y - d₂.R) + 2 * a₂.P * d₂.X - (d₂.R + d₂.Y - 2) ≤ 0)
    (hg : bump w ((growSides bendLeft a₀.p a₁.p a₂.p d₀ d₁ d₂).real (2 ^ 20)) ≤ g) (hg0 : 0 ≤ g) :
    mix w ![a₀.P, a₁.P, a₂.P] ^ 2 * (mix w ![d₀.Y, d₁.Y, d₂.Y] - (mix w ![d₀.R, d₁.R, d₂.R] + g)) + 2 * mix w ![a₀.P, a₁.P, a₂.P] * mix w ![d₀.X, d₁.X, d₂.X]
      - (mix w ![d₀.R, d₁.R, d₂.R] + g + mix w ![d₀.Y, d₁.Y, d₂.Y] - 2) ≤ 0 := by
  set qm := Nat.min a₀.p (Nat.min a₁.p a₂.p) with hqm
  set m := Nat.max (d₀.r + 0x400000 - d₀.y) (Nat.max (d₁.r + 0x400000 - d₁.y) (d₂.r + 0x400000 - d₂.y)) with hm
  have hq := min3_le a₀.p a₁.p a₂.p
  have hmm := le_max3 (d₀.r + 0x400000 - d₀.y) (d₁.r + 0x400000 - d₁.y) (d₂.r + 0x400000 - d₂.y)
  rw [← hqm] at hq
  rw [← hm] at hmm
  have hc : 0 < 0x100000000 + qm * qm := by omega
  have mb : ∀ d : IDisc, d.r + 0x400000 - d.y ≤ m → d.R - d.Y ≤ (m : ℝ) / 2 ^ 20 := fun d h => by
    have h1 : ((d.r + 0x400000 : ℕ) : ℝ) - d.y ≤ m := (le_sub_cast _ _).trans (by exact_mod_cast h)
    push_cast at h1; rw [r_cast, y_cast] at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  have qb : ∀ a : Param, qm ≤ a.p → ((0x100000000 + qm * qm : ℕ) : ℝ) / 2 ^ 32 ≤ 1 + a.P ^ 2 := fun a h => by
    have h1 : (qm : ℝ) ≤ a.p := by exact_mod_cast h
    have h2 : (qm : ℝ) * qm ≤ a.p * a.p := mul_self_le_mul_self (by positivity) h1
    rw [p_cast] at h2
    push_cast; rw [div_le_iff₀ (by positivity)]; linarith
  have := side_sound hw (q := ![a₀.P, a₁.P, a₂.P]) (x := ![d₀.X, d₁.X, d₂.X]) (y := ![d₀.Y, d₁.Y, d₂.Y]) (r := ![d₀.R, d₁.R, d₂.R])
    (e := (growSides bendLeft a₀.p a₁.p a₂.p d₀ d₁ d₂).real (2 ^ 20)) (s := 1) (c := ((0x100000000 + qm * qm : ℕ) : ℝ) / 2 ^ 32) (m := m / 2 ^ 20) (g := g)
    (fun k => by fin_cases k <;> simp <;> linarith)
    (fun k => by fin_cases k; exacts [mb d₀ hmm.1, mb d₁ hmm.2.1, mb d₂ hmm.2.2])
    (fun k => by fin_cases k; exacts [qb a₀ hq.1, qb a₁ hq.2.1, qb a₂ hq.2.2])
    (fun k => by fin_cases k; exacts [a₀.P_nonneg, a₁.P_nonneg, a₂.P_nonneg])
    (by rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith [mul_self_nonneg (qm : ℝ)])
    (fun i => by
      have key : ∀ (a a' : Param) (d d' : IDisc), -((a.P ^ 2 - a'.P ^ 2) * ((d.Y - d.R) - (d'.Y - d'.R)) + (a.P - a'.P) * (1 * (2 * d.X) - 1 * (2 * d'.X))) + (a.P - a'.P) * (a.P - a'.P) * (m / 2 ^ 20)
          ≤ ((0x100000000 + qm * qm : ℕ) : ℝ) / 2 ^ 32 * ((growSide bendLeft (0x100000000 + qm * qm) m a.p a'.p d d' : ℝ) / 2 ^ 20) := fun a a' d d' => by
        have h := growSide_left (m := m) (q := a.p) (q' := a'.p) (d := d) (d' := d') hc
        simp only [r_cast, x_cast, y_cast, p_cast] at h
        rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
        linarith
      fin_cases i
      · exact key a₀ a₁ d₀ d₁
      · exact key a₀ a₂ d₀ d₂
      · exact key a₁ a₂ d₁ d₂)
    hg hg0
  linarith

/-! ### Discs -/

/-- `x² + y² - r²` for a disc. -/
noncomputable def _root_.Malfatti.Cores.IDisc.S (d : IDisc) : ℝ := d.X ^ 2 + d.Y ^ 2 - d.R ^ 2

/-- The same for the difference of two discs. -/
noncomputable def sig (d d' : IDisc) : ℝ := (d.X - d'.X) ^ 2 + (d.Y - d'.Y) ^ 2 - (d.R - d'.R) ^ 2

lemma power_cast (d : IDisc) : (power d : ℝ) = d.S * 2 ^ 40 := by
  simp only [power, IDisc.S]; push_cast; rw [norm_cast', r_cast]; ring

lemma sigma_cast (d d' : IDisc) : (sigma d d' : ℝ) = sig d d' * 2 ^ 40 := by
  simp only [sigma, sig]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, dist_sq, dist_sq, dist_sq]
  simp only [r_cast, x_cast, y_cast]; ring

lemma toNat_ge (z : ℤ) : (z : ℝ) ≤ (z.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat z

/-- The number `m` in `growBottom` and `growThird`: `S` is at least `-m` for the means. -/
lemma below_S (hw : IsWeight w) {d₀ d₁ d₂ : IDisc} :
    -((((max (-power d₀) (max (-power d₁) (-power d₂))).toNat + (max (sigma d₀ d₁) (max (sigma d₀ d₂) (sigma d₁ d₂))).toNat : ℕ) : ℝ) / 2 ^ 40)
      ≤ mix w ![d₀.S, d₁.S, d₂.S] - 1 * bump w ![sig d₀ d₁, sig d₀ d₂, sig d₁ d₂] := by
  set u := (max (-power d₀) (max (-power d₁) (-power d₂))).toNat
  set v := (max (sigma d₀ d₁) (max (sigma d₀ d₂) (sigma d₁ d₂))).toNat
  have hu : ∀ d, power d = power d₀ ∨ power d = power d₁ ∨ power d = power d₂ → -((u : ℝ) / 2 ^ 40) ≤ d.S := fun d h => by
    have h1 : -power d ≤ max (-power d₀) (max (-power d₁) (-power d₂)) := by rcases h with h | h | h <;> rw [h] <;> simp
    have h2 : ((-power d : ℤ) : ℝ) ≤ u := (Int.cast_le.2 h1).trans (toNat_ge _)
    push_cast at h2; rw [power_cast] at h2
    rw [neg_le, le_div_iff₀ (by positivity)]; linarith
  have hv : ∀ d d', sigma d d' = sigma d₀ d₁ ∨ sigma d d' = sigma d₀ d₂ ∨ sigma d d' = sigma d₁ d₂ → sig d d' ≤ (v : ℝ) / 2 ^ 40 := fun d d' h => by
    have h1 : sigma d d' ≤ max (sigma d₀ d₁) (max (sigma d₀ d₂) (sigma d₁ d₂)) := by rcases h with h | h | h <;> rw [h] <;> simp
    have h2 : ((sigma d d' : ℤ) : ℝ) ≤ v := (Int.cast_le.2 h1).trans (toNat_ge _)
    rw [sigma_cast] at h2
    rwa [le_div_iff₀ (by positivity)]
  have h1 : -((u : ℝ) / 2 ^ 40) ≤ mix w ![d₀.S, d₁.S, d₂.S] := hw.le_mix fun k => by
    fin_cases k
    exacts [hu d₀ (.inl rfl), hu d₁ (.inr (.inl rfl)), hu d₂ (.inr (.inr rfl))]
  have h2 : bump w ![sig d₀ d₁, sig d₀ d₂, sig d₁ d₂] ≤ (v : ℝ) / 2 ^ 40 / 3 := hw.bump_le_third (by positivity) fun k => by
    fin_cases k
    exacts [hv d₀ d₁ (.inl rfl), hv d₀ d₂ (.inr (.inl rfl)), hv d₁ d₂ (.inr (.inr rfl))]
  have h3 : (0 : ℝ) ≤ (v : ℝ) / 2 ^ 40 := by positivity
  push_cast; linarith

/-- `S` for the means. -/
lemma mean_S (hw : IsWeight w) (d₀ d₁ d₂ : IDisc) :
    mix w ![d₀.X, d₁.X, d₂.X] ^ 2 + mix w ![d₀.Y, d₁.Y, d₂.Y] ^ 2 - mix w ![d₀.R, d₁.R, d₂.R] ^ 2 = mix w ![d₀.S, d₁.S, d₂.S] - 1 * bump w ![sig d₀ d₁, sig d₀ d₂, sig d₁ d₂] := by
  rw [hw.mix_sq, hw.mix_sq, hw.mix_sq]
  simp [mix, bump, IDisc.S, sig]; ring

/-- Rounding of the growth for a disc: `x / 2^53 + 1`. -/
lemma grow_round (x : ℕ) : (x : ℝ) / 2 ^ 72 ≤ 2 * (((x / 0x20000000000000 + 1 : ℕ) : ℝ) / 2 ^ 20) := by
  have h := le_div_succ x (c := 0x20000000000000) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  push_cast at h ⊢; linarith

end Check

end Cores

end Malfatti
