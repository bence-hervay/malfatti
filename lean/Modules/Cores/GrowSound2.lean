import Modules.Cores.GrowSound

/-!
# The growth of the discs is enough: nodes that are discs
-/

namespace Malfatti

namespace Cores

namespace Check

variable {w : Fin 3 → ℝ}

/-- The term for the change of the curvature. -/
lemma turn_le (a b : ℤ) : -((a : ℝ) * b) ≤ ((-(a * b)).toNat : ℝ) := by
  have := toNat_ge (-(a * b))
  push_cast at this ⊢; linarith

/-- The term with `-σ`. -/
lemma neg_sigma_le (d d' : IDisc) : max 0 (-sig d d') ≤ ((-(sigma d d')).toNat : ℝ) / 2 ^ 40 := by
  refine max_le (by positivity) ?_
  have := toNat_ge (-(sigma d d'))
  push_cast at this; rw [sigma_cast] at this
  rw [le_div_iff₀ (by positivity)]; linarith

/-- One pair of corners in `growBottom` for `t²`. -/
lemma pair_sq (m top : ℕ) (a a' : Param) (d d' : IDisc) :
          -((a.P ^ 2 - a'.P ^ 2) * (d.S - d'.S) + (0 - 0) * (0 - 0) + (a.P - a'.P) * (0 - 0)) + (a.P - a'.P) * (a.P - a'.P) * ((m : ℝ) / 2 ^ 40) + (top : ℝ) / 2 ^ 32 * max 0 (-sig d d')
          ≤ 2 * ((((-(((a.p * a.p : ℕ) - (a'.p * a'.p : ℕ) : ℤ) * (power d - power d'))).toNat + dist a.p a'.p * dist a.p a'.p * m + top * (-(sigma d d')).toNat) / 0x20000000000000 + 1 : ℕ) / 2 ^ 20) := by
  refine le_trans ?_ (grow_round _)
  have k1 := turn_le ((a.p * a.p : ℕ) - (a'.p * a'.p : ℕ) : ℤ) (power d - power d')
  have k2 := dist_sq a.p a'.p
  have k3 := mul_le_mul_of_nonneg_left (neg_sigma_le d d') (show (0 : ℝ) ≤ (top : ℝ) / 2 ^ 32 by positivity)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul _ m, k2, Nat.cast_mul top]
  rw [le_div_iff₀ (by positivity)]
  rw [Int.cast_sub, Int.cast_sub, power_cast, power_cast, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, p_cast, p_cast] at k1
  rw [p_cast, p_cast]
  have k4 : (top : ℝ) / 2 ^ 32 * (((-(sigma d d')).toNat : ℝ) / 2 ^ 40) * 2 ^ 72 = top * ((-(sigma d d')).toNat : ℝ) := by ring
  linarith

/-- One pair of corners in `growBottom` for `k`. -/
lemma pair_lin (top : ℕ) (a a' : Param) (d d' : IDisc) :
          -(((0 : ℝ) ^ 2 - 0 ^ 2) * (0 - 0) + (a.P - a'.P) * (d.S - d'.S) + (0 - 0) * (0 - 0)) + (0 - 0) * (0 - 0) * 0 + (top : ℝ) / 2 ^ 32 * max 0 (-sig d d')
          ≤ 2 * ((((-(((0x10000 * a.p : ℕ) - (0x10000 * a'.p : ℕ) : ℤ) * (power d - power d'))).toNat + 0 + top * (-(sigma d d')).toNat) / 0x20000000000000 + 1 : ℕ) / 2 ^ 20) := by
  refine le_trans ?_ (grow_round _)
  have k1 := turn_le ((0x10000 * a.p : ℕ) - (0x10000 * a'.p : ℕ) : ℤ) (power d - power d')
  have k3 := mul_le_mul_of_nonneg_left (neg_sigma_le d d') (show (0 : ℝ) ≤ (top : ℝ) / 2 ^ 32 by positivity)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul top]
  rw [le_div_iff₀ (by positivity)]
  rw [Int.cast_sub, Int.cast_sub, power_cast, power_cast, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, p_cast, p_cast] at k1
  have k4 : (top : ℝ) / 2 ^ 32 * (((-(sigma d d')).toNat : ℝ) / 2 ^ 40) * 2 ^ 72 = top * ((-(sigma d d')).toNat : ℝ) := by ring
  push_cast at k1 ⊢
  linarith

/-- One pair of corners in `growThird`. -/
lemma pair_third (m top : ℕ) (a a' : Param) (d d' : IDisc) :
          -((a.Q ^ 2 - a'.Q ^ 2) * (d.S - d'.S) + (a.P - a'.P) * (2 * (d.Y - d.R) - d.S - (2 * (d'.Y - d'.R) - d'.S)) + (a.Q - a'.Q) * (4 * d.X - 4 * d'.X))
            + (a.Q - a'.Q) * (a.Q - a'.Q) * ((m : ℝ) / 2 ^ 40) + (top : ℝ) / 2 ^ 32 * max 0 (-sig d d')
          ≤ 2 * ((((-(((a.q * a.q : ℕ) - (a'.q * a'.q : ℕ) : ℤ) * (power d - power d')
              + 0x10000 * ((a.p : ℤ) - a'.p) * (0x200000 * (((d.y : ℤ) - d.r) - ((d'.y : ℤ) - d'.r)) - (power d - power d'))
              + 0x4000000000 * ((a.q : ℤ) - a'.q) * ((d.x : ℤ) - d'.x))).toNat + dist a.q a'.q * dist a.q a'.q * m + top * (-(sigma d d')).toNat) / 0x20000000000000 + 1 : ℕ) / 2 ^ 20) := by
  refine le_trans ?_ (grow_round _)
  have k1 := toNat_ge (-(((a.q * a.q : ℕ) - (a'.q * a'.q : ℕ) : ℤ) * (power d - power d')
        + 0x10000 * ((a.p : ℤ) - a'.p) * (0x200000 * (((d.y : ℤ) - d.r) - ((d'.y : ℤ) - d'.r)) - (power d - power d'))
        + 0x4000000000 * ((a.q : ℤ) - a'.q) * ((d.x : ℤ) - d'.x)))
  have k2 := dist_sq a.q a'.q
  have k3 := mul_le_mul_of_nonneg_left (neg_sigma_le d d') (show (0 : ℝ) ≤ (top : ℝ) / 2 ^ 32 by positivity)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul _ m, k2, Nat.cast_mul top]
  rw [le_div_iff₀ (by positivity)]
  have k4 : (top : ℝ) / 2 ^ 32 * (((-(sigma d d')).toNat : ℝ) / 2 ^ 40) * 2 ^ 72 = top * ((-(sigma d d')).toNat : ℝ) := by ring
  generalize (-(((a.q * a.q : ℕ) - (a'.q * a'.q : ℕ) : ℤ) * (power d - power d')
        + 0x10000 * ((a.p : ℤ) - a'.p) * (0x200000 * (((d.y : ℤ) - d.r) - ((d'.y : ℤ) - d'.r)) - (power d - power d'))
        + 0x4000000000 * ((a.q : ℤ) - a'.q) * ((d.x : ℤ) - d'.x))).toNat = T at k1 ⊢
  push_cast at k1
  simp only [power_cast, p_cast, q_cast, x_cast, y_cast, r_cast] at k1 ⊢
  linarith

/-- The disc at the bottom with curvature `t²`. -/
lemma bottom_sq (hw : IsWeight w) {a₀ a₁ a₂ : Param} {d₀ d₁ d₂ : IDisc} {g : ℝ}
    (h₀ : a₀.P ^ 2 * d₀.S + 2 * (d₀.Y - d₀.R) ≤ 0) (h₁ : a₁.P ^ 2 * d₁.S + 2 * (d₁.Y - d₁.R) ≤ 0) (h₂ : a₂.P ^ 2 * d₂.S + 2 * (d₂.Y - d₂.R) ≤ 0)
    (hg : bump w ((growBottom true a₀.p a₁.p a₂.p d₀ d₁ d₂).real (2 ^ 20)) ≤ g) (hg0 : 0 ≤ g) :
    mix w ![a₀.P, a₁.P, a₂.P] ^ 2 * (mix w ![d₀.X, d₁.X, d₂.X] ^ 2 + mix w ![d₀.Y, d₁.Y, d₂.Y] ^ 2 - (mix w ![d₀.R, d₁.R, d₂.R] + g) ^ 2)
      + 2 * (mix w ![d₀.Y, d₁.Y, d₂.Y] - (mix w ![d₀.R, d₁.R, d₂.R] + g)) ≤ 0 := by
  set m := (max (-power d₀) (max (-power d₁) (-power d₂))).toNat + (max (sigma d₀ d₁) (max (sigma d₀ d₂) (sigma d₁ d₂))).toNat with hm
  set top := Nat.max (a₀.p * a₀.p) (Nat.max (a₁.p * a₁.p) (a₂.p * a₂.p)) with htop
  have ht := le_max3 (a₀.p * a₀.p) (a₁.p * a₁.p) (a₂.p * a₂.p)
  rw [← htop] at ht
  have tb : ∀ a : Param, a.p * a.p ≤ top → 1 * a.P ^ 2 + 0 * 0 ≤ (top : ℝ) / 2 ^ 32 := fun a h => by
    have h1 : ((a.p * a.p : ℕ) : ℝ) ≤ top := by exact_mod_cast h
    push_cast at h1; rw [p_cast] at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  have h1 := hw.node_le (p := ![a₀.P, a₁.P, a₂.P]) (q := fun _ => 0) (A := ![d₀.S, d₁.S, d₂.S]) (B := fun _ => 0) (C := fun _ => 0)
    (D := ![2 * (d₀.Y - d₀.R), 2 * (d₁.Y - d₁.R), 2 * (d₂.Y - d₂.R)]) (σ := ![sig d₀ d₁, sig d₀ d₂, sig d₁ d₂]) (e := (growBottom true a₀.p a₁.p a₂.p d₀ d₁ d₂).real (2 ^ 20))
    (α := 1) (β := 0) (c := 2) (m := (m : ℝ) / 2 ^ 40) (κ := (top : ℝ) / 2 ^ 32)
    (fun k => by fin_cases k <;> simp <;> linarith)
    (by have := hw.le_mix (x := fun k => ![a₀.P, a₁.P, a₂.P] k ^ 2) (c := 0) (fun k => sq_nonneg _); linarith)
    (fun k => by fin_cases k; exacts [tb a₀ ht.1, tb a₁ ht.2.1, tb a₂ ht.2.2])
    (below_S hw)
    (fun i => by
      have key := pair_sq m top
      fin_cases i
      · exact key a₀ a₁ d₀ d₁
      · exact key a₀ a₂ d₀ d₂
      · exact key a₁ a₂ d₁ d₂)
  have hR : 0 ≤ mix w ![d₀.R, d₁.R, d₂.R] := hw.le_mix fun k => by fin_cases k; exacts [d₀.R_nonneg, d₁.R_nonneg, d₂.R_nonneg]
  have e1 : mix w ![2 * (d₀.Y - d₀.R), 2 * (d₁.Y - d₁.R), 2 * (d₂.Y - d₂.R)] = 2 * (mix w ![d₀.Y, d₁.Y, d₂.Y] - mix w ![d₀.R, d₁.R, d₂.R]) := by simp [mix]; ring
  rw [← mean_S hw, e1, hw.mix_const] at h1
  have h2 : 0 ≤ mix w ![a₀.P, a₁.P, a₂.P] ^ 2 * (2 * mix w ![d₀.R, d₁.R, d₂.R] * g + g ^ 2) := by positivity
  linarith

/-- The disc at the bottom with curvature `k`. -/
lemma bottom_lin (hw : IsWeight w) {a₀ a₁ a₂ : Param} {d₀ d₁ d₂ : IDisc} {g : ℝ}
    (h₀ : a₀.P * d₀.S + 2 * (d₀.Y - d₀.R) ≤ 0) (h₁ : a₁.P * d₁.S + 2 * (d₁.Y - d₁.R) ≤ 0) (h₂ : a₂.P * d₂.S + 2 * (d₂.Y - d₂.R) ≤ 0)
    (hg : bump w ((growBottom false a₀.p a₁.p a₂.p d₀ d₁ d₂).real (2 ^ 20)) ≤ g) (hg0 : 0 ≤ g) :
    mix w ![a₀.P, a₁.P, a₂.P] * (mix w ![d₀.X, d₁.X, d₂.X] ^ 2 + mix w ![d₀.Y, d₁.Y, d₂.Y] ^ 2 - (mix w ![d₀.R, d₁.R, d₂.R] + g) ^ 2)
      + 2 * (mix w ![d₀.Y, d₁.Y, d₂.Y] - (mix w ![d₀.R, d₁.R, d₂.R] + g)) ≤ 0 := by
  set m := (max (-power d₀) (max (-power d₁) (-power d₂))).toNat + (max (sigma d₀ d₁) (max (sigma d₀ d₂) (sigma d₁ d₂))).toNat with hm
  set top := Nat.max (0x10000 * a₀.p) (Nat.max (0x10000 * a₁.p) (0x10000 * a₂.p)) with htop
  have ht := le_max3 (0x10000 * a₀.p) (0x10000 * a₁.p) (0x10000 * a₂.p)
  rw [← htop] at ht
  have tb : ∀ a : Param, 0x10000 * a.p ≤ top → 0 * 0 ^ 2 + 1 * a.P ≤ (top : ℝ) / 2 ^ 32 := fun a h => by
    have h1 : ((0x10000 * a.p : ℕ) : ℝ) ≤ top := by exact_mod_cast h
    push_cast at h1; rw [p_cast] at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  have hP : 0 ≤ mix w ![a₀.P, a₁.P, a₂.P] := hw.le_mix fun k => by fin_cases k; exacts [a₀.P_nonneg, a₁.P_nonneg, a₂.P_nonneg]
  have h1 := hw.node_le (p := fun _ => 0) (q := ![a₀.P, a₁.P, a₂.P]) (A := fun _ => 0) (B := ![d₀.S, d₁.S, d₂.S]) (C := fun _ => 0)
    (D := ![2 * (d₀.Y - d₀.R), 2 * (d₁.Y - d₁.R), 2 * (d₂.Y - d₂.R)]) (σ := ![sig d₀ d₁, sig d₀ d₂, sig d₁ d₂]) (e := (growBottom false a₀.p a₁.p a₂.p d₀ d₁ d₂).real (2 ^ 20))
    (α := 0) (β := 1) (c := 2) (m := 0) (κ := (top : ℝ) / 2 ^ 32)
    (fun k => by fin_cases k <;> simp <;> linarith)
    (by linarith)
    (fun k => by fin_cases k; exacts [tb a₀ ht.1, tb a₁ ht.2.1, tb a₂ ht.2.2])
    (by rw [hw.mix_const]; linarith)
    (fun i => by
      have key := pair_lin top
      fin_cases i
      · exact key a₀ a₁ d₀ d₁
      · exact key a₀ a₂ d₀ d₂
      · exact key a₁ a₂ d₁ d₂)
  have hR : 0 ≤ mix w ![d₀.R, d₁.R, d₂.R] := hw.le_mix fun k => by fin_cases k; exacts [d₀.R_nonneg, d₁.R_nonneg, d₂.R_nonneg]
  have e1 : mix w ![2 * (d₀.Y - d₀.R), 2 * (d₁.Y - d₁.R), 2 * (d₂.Y - d₂.R)] = 2 * (mix w ![d₀.Y, d₁.Y, d₂.Y] - mix w ![d₀.R, d₁.R, d₂.R]) := by simp [mix]; ring
  rw [← mean_S hw, e1, hw.mix_const] at h1
  have h2 : 0 ≤ mix w ![a₀.P, a₁.P, a₂.P] * (2 * mix w ![d₀.R, d₁.R, d₂.R] * g + g ^ 2) := by positivity
  linarith

/-- The node `2` of a gap. -/
lemma third_sound (hw : IsWeight w) {a₀ a₁ a₂ : Param} {d₀ d₁ d₂ : IDisc} {g : ℝ}
    (h₀ : (a₀.Q ^ 2 - a₀.P) * d₀.S + 2 * a₀.P * (d₀.Y - d₀.R) + 4 * a₀.Q * d₀.X - 2 * (d₀.R + d₀.Y - 2) ≤ 0)
    (h₁ : (a₁.Q ^ 2 - a₁.P) * d₁.S + 2 * a₁.P * (d₁.Y - d₁.R) + 4 * a₁.Q * d₁.X - 2 * (d₁.R + d₁.Y - 2) ≤ 0)
    (h₂ : (a₂.Q ^ 2 - a₂.P) * d₂.S + 2 * a₂.P * (d₂.Y - d₂.R) + 4 * a₂.Q * d₂.X - 2 * (d₂.R + d₂.Y - 2) ≤ 0)
    (hpq : mix w ![a₀.P, a₁.P, a₂.P] ≤ mix w ![a₀.Q, a₁.Q, a₂.Q] ^ 2)
    (hg : bump w ((growThird a₀ a₁ a₂ d₀ d₁ d₂).real (2 ^ 20)) ≤ g) (hg0 : 0 ≤ g) :
    (mix w ![a₀.Q, a₁.Q, a₂.Q] ^ 2 - mix w ![a₀.P, a₁.P, a₂.P]) * (mix w ![d₀.X, d₁.X, d₂.X] ^ 2 + mix w ![d₀.Y, d₁.Y, d₂.Y] ^ 2 - (mix w ![d₀.R, d₁.R, d₂.R] + g) ^ 2)
      + 2 * mix w ![a₀.P, a₁.P, a₂.P] * (mix w ![d₀.Y, d₁.Y, d₂.Y] - (mix w ![d₀.R, d₁.R, d₂.R] + g)) + 4 * mix w ![a₀.Q, a₁.Q, a₂.Q] * mix w ![d₀.X, d₁.X, d₂.X]
      - 2 * (mix w ![d₀.R, d₁.R, d₂.R] + g + mix w ![d₀.Y, d₁.Y, d₂.Y] - 2) ≤ 0 := by
  set m := (max (-power d₀) (max (-power d₁) (-power d₂))).toNat + (max (sigma d₀ d₁) (max (sigma d₀ d₂) (sigma d₁ d₂))).toNat with hm
  set top := Nat.max (a₀.q * a₀.q - 0x10000 * a₀.p) (Nat.max (a₁.q * a₁.q - 0x10000 * a₁.p) (a₂.q * a₂.q - 0x10000 * a₂.p)) with htop
  have ht := le_max3 (a₀.q * a₀.q - 0x10000 * a₀.p) (a₁.q * a₁.q - 0x10000 * a₁.p) (a₂.q * a₂.q - 0x10000 * a₂.p)
  rw [← htop] at ht
  have tb : ∀ a : Param, a.q * a.q - 0x10000 * a.p ≤ top → 1 * a.Q ^ 2 + -1 * a.P ≤ (top : ℝ) / 2 ^ 32 := fun a h => by
    have h1 : ((a.q * a.q : ℕ) : ℝ) - (0x10000 * a.p : ℕ) ≤ top := (le_sub_cast _ _).trans (by exact_mod_cast h)
    push_cast at h1; rw [p_cast, q_cast] at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  have hP : 0 ≤ mix w ![a₀.P, a₁.P, a₂.P] := hw.le_mix fun k => by fin_cases k; exacts [a₀.P_nonneg, a₁.P_nonneg, a₂.P_nonneg]
  have h1 := hw.node_le (p := ![a₀.Q, a₁.Q, a₂.Q]) (q := ![a₀.P, a₁.P, a₂.P]) (A := ![d₀.S, d₁.S, d₂.S])
    (B := ![2 * (d₀.Y - d₀.R) - d₀.S, 2 * (d₁.Y - d₁.R) - d₁.S, 2 * (d₂.Y - d₂.R) - d₂.S]) (C := ![4 * d₀.X, 4 * d₁.X, 4 * d₂.X])
    (D := ![-(2 * (d₀.R + d₀.Y - 2)), -(2 * (d₁.R + d₁.Y - 2)), -(2 * (d₂.R + d₂.Y - 2))]) (σ := ![sig d₀ d₁, sig d₀ d₂, sig d₁ d₂]) (e := (growThird a₀ a₁ a₂ d₀ d₁ d₂).real (2 ^ 20))
    (α := 1) (β := -1) (c := 2) (m := (m : ℝ) / 2 ^ 40) (κ := (top : ℝ) / 2 ^ 32)
    (fun k => by fin_cases k <;> simp <;> linarith)
    (by
      have h3 := hw.mix_sq ![a₀.Q, a₁.Q, a₂.Q]
      have h4 := hw.bump_nonneg (e := cov ![a₀.Q, a₁.Q, a₂.Q] ![a₀.Q, a₁.Q, a₂.Q]) fun i => by fin_cases i <;> simp [mul_self_nonneg]
      linarith)
    (fun k => by fin_cases k; exacts [tb a₀ ht.1, tb a₁ ht.2.1, tb a₂ ht.2.2])
    (below_S hw)
    (fun i => by
      have key := pair_third m top
      fin_cases i
      · exact key a₀ a₁ d₀ d₁
      · exact key a₀ a₂ d₀ d₂
      · exact key a₁ a₂ d₁ d₂)
  have hR : 0 ≤ mix w ![d₀.R, d₁.R, d₂.R] := hw.le_mix fun k => by fin_cases k; exacts [d₀.R_nonneg, d₁.R_nonneg, d₂.R_nonneg]
  have e1 : mix w ![-(2 * (d₀.R + d₀.Y - 2)), -(2 * (d₁.R + d₁.Y - 2)), -(2 * (d₂.R + d₂.Y - 2))] = -(2 * (mix w ![d₀.R, d₁.R, d₂.R] + mix w ![d₀.Y, d₁.Y, d₂.Y] - 2)) := by
    have := hw.sum; simp [mix]; linear_combination 4 * this
  have e2 : mix w ![2 * (d₀.Y - d₀.R) - d₀.S, 2 * (d₁.Y - d₁.R) - d₁.S, 2 * (d₂.Y - d₂.R) - d₂.S]
      = 2 * (mix w ![d₀.Y, d₁.Y, d₂.Y] - mix w ![d₀.R, d₁.R, d₂.R]) - mix w ![d₀.S, d₁.S, d₂.S] := by simp [mix]; ring
  have e3 : mix w ![4 * d₀.X, 4 * d₁.X, 4 * d₂.X] = 4 * mix w ![d₀.X, d₁.X, d₂.X] := by simp [mix]; ring
  have e4 := mean_S hw d₀ d₁ d₂
  rw [e1, e2, e3] at h1
  have h2 : 0 ≤ (mix w ![a₀.Q, a₁.Q, a₂.Q] ^ 2 - mix w ![a₀.P, a₁.P, a₂.P]) * (2 * mix w ![d₀.R, d₁.R, d₂.R] * g + g ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ mix w ![a₀.P, a₁.P, a₂.P] * g := mul_nonneg hP hg0
  have h4 : bump w ![sig d₀ d₁, sig d₀ d₂, sig d₁ d₂] = mix w ![d₀.S, d₁.S, d₂.S] - (mix w ![d₀.X, d₁.X, d₂.X] ^ 2 + mix w ![d₀.Y, d₁.Y, d₂.Y] ^ 2 - mix w ![d₀.R, d₁.R, d₂.R] ^ 2) := by linarith
  rw [h4] at h1
  linarith

/-! ### All nodes -/

/-- **Cells**: if the discs reach the node at the corners, their mean reaches it with a radius that is larger by the bump of `grow`. -/
theorem grow_sound (hw : IsWeight w) {K : Kind} {node : ℕ} {a₀ a₁ a₂ : Param} {d₀ d₁ d₂ : IDisc} {g : ℝ}
    (h₀ : Reach K a₀.P a₀.Q node d₀.X d₀.Y d₀.R) (h₁ : Reach K a₁.P a₁.Q node d₁.X d₁.Y d₁.R) (h₂ : Reach K a₂.P a₂.Q node d₂.X d₂.Y d₂.R)
    (hpq : K = .gap → mix w ![a₀.P, a₁.P, a₂.P] ≤ mix w ![a₀.Q, a₁.Q, a₂.Q] ^ 2)
    (hg : bump w ((grow K a₀ a₁ a₂ node d₀ d₁ d₂).real (2 ^ 20)) ≤ g) (hg0 : 0 ≤ g) :
    Reach K (mix w ![a₀.P, a₁.P, a₂.P]) (mix w ![a₀.Q, a₁.Q, a₂.Q]) node (mix w ![d₀.X, d₁.X, d₂.X]) (mix w ![d₀.Y, d₁.Y, d₂.Y]) (mix w ![d₀.R, d₁.R, d₂.R] + g) := by
  match K, node with
  | .triangle, 0 =>
    have : mix w ![d₀.Y, d₁.Y, d₂.Y] ≤ mix w ![d₀.R, d₁.R, d₂.R] := hw.mix_le fun k => by fin_cases k; exacts [h₀, h₁, h₂]
    simp only [Reach]; linarith
  | .corner, 0 => exact bottom_sq hw h₀ h₁ h₂ hg hg0
  | .gap, 0 => exact bottom_lin hw h₀ h₁ h₂ hg hg0
  | .gap, 1 =>
    have h := hw.overlap (x := ![d₀.X, d₁.X, d₂.X]) (y := ![d₀.Y - 1, d₁.Y - 1, d₂.Y - 1]) (ρ := ![d₀.R + 1, d₁.R + 1, d₂.R + 1])
      (fun k => by fin_cases k; exacts [add_nonneg d₀.R_nonneg zero_le_one, add_nonneg d₁.R_nonneg zero_le_one, add_nonneg d₂.R_nonneg zero_le_one])
      (fun k => by fin_cases k; exacts [h₀, h₁, h₂]) hg0
    have e1 : mix w ![d₀.Y - 1, d₁.Y - 1, d₂.Y - 1] = mix w ![d₀.Y, d₁.Y, d₂.Y] - 1 := by have := hw.sum; simp [mix]; linear_combination -this
    have e2 : mix w ![d₀.R + 1, d₁.R + 1, d₂.R + 1] = mix w ![d₀.R, d₁.R, d₂.R] + 1 := by have := hw.sum; simp [mix]; linear_combination this
    rw [e1, e2] at h
    simp only [Reach]; linarith
  | .triangle, 1 => exact right_sound hw h₀ h₁ h₂ hg hg0
  | .corner, 1 => exact right_sound hw h₀ h₁ h₂ hg hg0
  | .gap, _ + 2 => exact third_sound hw h₀ h₁ h₂ (hpq rfl) hg hg0
  | .triangle, _ + 2 => exact left_sound hw h₀ h₁ h₂ hg hg0
  | .corner, _ + 2 => exact left_sound hw h₀ h₁ h₂ hg hg0

end Check

end Cores

end Malfatti
