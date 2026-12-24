import Modules.Cores.GrowSound
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Bounds for the gasket in a cell

Curvatures of gasket discs are bounded from above by means of numbers at the corners (`Ub`). The square of a radius is bounded from below by tangents: `tangent_le` for one over a curvature, `powTangent_le` for the
discs of a chain.
-/

namespace Malfatti

namespace Cores

/-! ### Real numbers -/

variable {w x : Fin 3 → ℝ}

/-- Powers are convex. -/
lemma IsWeight.pow_mix_le (hw : IsWeight w) (hx : ∀ k, 0 ≤ x k) : ∀ j : ℕ, mix w x ^ j ≤ mix w fun k => x k ^ j
  | 0 => by simp only [pow_zero]; exact (hw.mix_const 1).ge
  | j + 1 => by
    have h1 := mul_le_mul_of_nonneg_right (hw.pow_mix_le hx j) (hw.le_mix hx)
    rw [hw.mix_mul, ← pow_succ] at h1
    have h2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ (a ^ j - b ^ j) * (a - b) := fun a b ha hb => by
      rcases le_total a b with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ ha h j)) (sub_nonpos.2 h)
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hb h j)) (sub_nonneg.2 h)
    have h3 : 0 ≤ bump w (cov (fun k => x k ^ j) x) := hw.bump_nonneg fun k => by
      fin_cases k
      exacts [h2 _ _ (hx 0) (hx 1), h2 _ _ (hx 0) (hx 2), h2 _ _ (hx 1) (hx 2)]
    simp only [← pow_succ] at h1
    linarith

/-- A quadratic form is more than `c` at the mean, if it is at least `c` for all pairs of corners and more than `c` at a corner that has some weight. -/
lemma IsWeight.lt_polar (hw : IsWeight w) {c : ℝ} (B : Fin 3 → Fin 3 → ℝ) (h : ∀ k l, c ≤ B k l) {k : Fin 3} (hk : 0 < w k) (hB : c < B k k) :
    c < mix w fun k => mix w fun l => B k l := by
  have h1 : ∀ i j, 0 ≤ w i * w j * (B i j - c) := fun i j => mul_nonneg (mul_nonneg (hw.nonneg i) (hw.nonneg j)) (sub_nonneg.2 (h i j))
  have h2 : 0 < w k * w k * (B k k - c) := mul_pos (mul_pos hk hk) (sub_pos.2 hB)
  have h3 : (mix w fun k => mix w fun l => B k l) - c = w 0 * w 0 * (B 0 0 - c) + w 0 * w 1 * (B 0 1 - c) + w 0 * w 2 * (B 0 2 - c) + w 1 * w 0 * (B 1 0 - c) + w 1 * w 1 * (B 1 1 - c)
      + w 1 * w 2 * (B 1 2 - c) + w 2 * w 0 * (B 2 0 - c) + w 2 * w 1 * (B 2 1 - c) + w 2 * w 2 * (B 2 2 - c) := by
    have : w 2 = 1 - w 0 - w 1 := by linarith [hw.sum]
    simp only [mix, this]; ring
  have := h1 0 0; have := h1 0 1; have := h1 0 2; have := h1 1 0; have := h1 1 1; have := h1 1 2; have := h1 2 0; have := h1 2 1; have := h1 2 2
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h2 <;> linarith

/-- `r² ≥ y² (3 - 2 y / r)`. -/
lemma sq_ge_tangent {r c y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) (hc : 1 / r ≤ c) : y ^ 2 * (3 - 2 * y * c) ≤ r ^ 2 := by
  have h1 : y ^ 2 * (3 - 2 * y * c) ≤ y ^ 2 * (3 - 2 * y * (1 / r)) := by
    have := mul_le_mul_of_nonneg_left hc (pow_nonneg hy 3); nlinarith
  refine h1.trans ?_
  have h2 : r ^ 2 - y ^ 2 * (3 - 2 * y * (1 / r)) = (r - y) ^ 2 * (r + 2 * y) / r := by field_simp; ring
  have h3 : 0 ≤ (r - y) ^ 2 * (r + 2 * y) / r := by positivity
  linarith

/-- The tangent of a power. -/
lemma pow_ge_tangent {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (m : ℕ) : τ ^ (m + 1) * ((m + 2) * t - (m + 1) * τ) ≤ t ^ (m + 2) := by
  rcases hτ.eq_or_lt with rfl | hτ
  · simp; positivity
  · have h := one_add_mul_le_pow (a := t / τ - 1) (by have : 0 ≤ t / τ := by positivity
                                                      linarith) (m + 2)
    rw [show 1 + (t / τ - 1) = t / τ by ring, div_pow, le_div_iff₀ (by positivity)] at h
    refine le_trans (le_of_eq ?_) h
    push_cast
    field_simp
    ring

/-- `t = √(1 + v²) - v` is at least `α - (1 - β) v`. -/
lemma tan_ge_tangent {t v α β : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (h : 1 - t ^ 2 = 2 * t * v) (hab : α ^ 2 + β ^ 2 ≤ 1) : α - (1 - β) * v ≤ t := by
  have h1 : (α + β * v) ^ 2 ≤ (t + v) ^ 2 := by
    have : (t + v) ^ 2 = 1 + v ^ 2 := by linarith
    rw [this]
    nlinarith [sq_nonneg (α * v - β), mul_nonneg (sub_nonneg.2 hab) (by positivity : 0 ≤ 1 + v ^ 2)]
  have := (abs_le.1 (abs_le_of_sq_le_sq h1 (by positivity))).2
  linarith

/-- `1 / t = v + √(1 + v²)` is at most `σ`. -/
lemma inv_le_of {t v V σ : ℝ} (ht : 0 < t) (h : 1 - t ^ 2 = 2 * t * v) (hV : v ≤ V) (hσ : 0 ≤ σ) (h1 : 1 ≤ σ ^ 2 - 2 * V * σ) : 1 / t ≤ σ := by
  rw [div_le_iff₀ ht]
  by_contra hlt
  push Not at hlt
  have h2 : 1 ≤ σ ^ 2 - 2 * v * σ := by nlinarith
  have h3 : t * 1 ≤ t * (σ ^ 2 - 2 * v * σ) := mul_le_mul_of_nonneg_left h2 ht.le
  have h4 : t * (σ ^ 2 - 2 * v * σ) = t * σ ^ 2 - σ * (1 - t ^ 2) := by rw [h]; ring
  have h5 : (σ * t - 1) * (σ + t) = t * σ ^ 2 - σ * (1 - t ^ 2) - t := by ring
  have h6 : (σ * t - 1) * (σ + t) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

namespace Check

/-! ### Upper bounds -/

/-- `x` is at most the mean of `s`, in units `2⁻³⁰`. -/
def Ub (w : Fin 3 → ℝ) (x : ℝ) (s : Three) : Prop := x ≤ mix w (s.real (2 ^ 30))

lemma Ub.add {x y : ℝ} {s t : Three} (hx : Ub w x s) (hy : Ub w y t) : Ub w (x + y) (s.add t) := by
  unfold Ub at *
  refine (add_le_add hx hy).trans (le_of_eq ?_)
  simp [Three.add, Three.map₂, Three.real, mix]; ring

lemma Ub.one (hw : IsWeight w) : Ub w 1 .one := by
  have : Three.one.real (2 ^ 30) = fun _ => 1 := by funext k; fin_cases k <;> norm_num [Three.one, Three.real]
  unfold Ub; rw [this, hw.mix_const]

lemma Ub.zero : Ub w 0 ⟨0, 0, 0⟩ := by simp [Ub, Three.real, mix]

lemma up_ge (a b : ℕ) : (a : ℝ) / 2 ^ 30 * (b / 2 ^ 30) ≤ (up a b : ℝ) / 2 ^ 30 := by
  have h := le_div_succ (a * b) (c := 0x40000000) (by norm_num)
  have h2 : ((a * b : ℕ) : ℝ) ≤ 2 ^ 30 * (up a b : ℝ) := by refine h.trans (le_of_eq ?_); norm_num [up]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at h2
  nlinarith

lemma pow_real (s : Three) (k : Fin 3) : ∀ j, s.real (2 ^ 30) k ^ j ≤ (s.pow j).real (2 ^ 30) k
  | 0 => by fin_cases k <;> norm_num [Three.pow, Three.one, Three.real]
  | j + 1 => by
    have ih := pow_real s k j
    have h0 : 0 ≤ s.real (2 ^ 30) k := by fin_cases k <;> simp only [Three.real] <;> simp <;> positivity
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right ih h0).trans ?_
    fin_cases k
    exacts [up_ge _ _, up_ge _ _, up_ge _ _]

lemma Ub.pow (hw : IsWeight w) {x : ℝ} {s : Three} (hx : 0 ≤ x) (h : Ub w x s) (j : ℕ) : Ub w (x ^ j) (s.pow j) :=
  (pow_le_pow_left₀ hx h j).trans ((hw.pow_mix_le (fun k => by fin_cases k <;> simp only [Three.real] <;> simp <;> positivity) j).trans (hw.mix_le fun k => pow_real s k j))

/-- The curvature of the disc in a gap. -/
def walkR (a b c o : ℝ) : List ℕ → ℝ
  | [] => a + b + c + (o + o)
  | i :: p =>
    let w := a + b + c + (o + o)
    match i with
    | 0 => walkR w b c (o + b + c) p
    | 1 => walkR a w c (o + c + a) p
    | _ => walkR a b w (o + a + b) p

lemma Ub.walk : ∀ (p : List ℕ) {a b c o : ℝ} {A B C O : Three}, Ub w a A → Ub w b B → Ub w c C → Ub w o O → Ub w (walkR a b c o p) (walk A B C O p)
  | [], _, _, _, _, _, _, _, _, ha, hb, hc, ho => ((ha.add hb).add hc).add (ho.add ho)
  | 0 :: p, _, _, _, _, _, _, _, _, ha, hb, hc, ho => Ub.walk p (((ha.add hb).add hc).add (ho.add ho)) hb hc ((ho.add hb).add hc)
  | 1 :: p, _, _, _, _, _, _, _, _, ha, hb, hc, ho => Ub.walk p ha (((ha.add hb).add hc).add (ho.add ho)) hc ((ho.add hc).add ha)
  | (_ + 2) :: p, _, _, _, _, _, _, _, _, ha, hb, hc, ho => Ub.walk p ha hb (((ha.add hb).add hc).add (ho.add ho)) ((ho.add ha).add hb)

/-! ### Pairs of corners -/

lemma pairs3_all {B : ℕ → ℕ → Bool} (h : pairs3 B = true) (hs : ∀ k l, B k l = B l k) (k l : Fin 3) : B k l = true := by
  simp only [pairs3, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  fin_cases k <;> fin_cases l
  exacts [h0, h3, h4, (hs _ _).trans h3, h1, h5, (hs _ _).trans h4, (hs _ _).trans h5, h2]

lemma get_real (x : Three) (u : ℝ) (k : Fin 3) : (x.get k : ℝ) / u = x.real u k := by fin_cases k <;> rfl
lemma pick_P (a₀ a₁ a₂ : Param) (k : Fin 3) : (pick a₀ a₁ a₂ k).P = ![a₀.P, a₁.P, a₂.P] k := by fin_cases k <;> rfl
lemma pick_Q (a₀ a₁ a₂ : Param) (k : Fin 3) : (pick a₀ a₁ a₂ k).Q = ![a₀.Q, a₁.Q, a₂.Q] k := by fin_cases k <;> rfl

lemma polar_two (w x y : Fin 3 → ℝ) : (mix w fun k => mix w fun l => x k * y l + x l * y k) = 2 * (mix w x * mix w y) := by unfold mix; ring

/-- The inverse of `t` in terms of `v = (1 - t²) / (2 t)`. -/
lemma inv_ub (hw : IsWeight w) {t v : ℝ} {V S : Three} (ht : 0 < t) (h : 1 - t ^ 2 = 2 * t * v) (hV : Ub w v V) (hS : invOK V S = true) : Ub w (1 / t) S := by
  have h1 := pairs3_all hS fun k l => by simp only [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have hS0 : 0 ≤ mix w (S.real (2 ^ 30)) := hw.le_mix fun k => by rw [← get_real]; positivity
  refine inv_le_of ht h hV hS0 ?_
  have h2 := hw.polar_le (c := 1) (fun k l => S.real (2 ^ 30) k * S.real (2 ^ 30) l - (V.real (2 ^ 30) k * S.real (2 ^ 30) l + V.real (2 ^ 30) l * S.real (2 ^ 30) k)) fun k l => by
    have h3 := cast_le (h1 k l)
    simp only [← get_real]
    push_cast at h3
    have : (S.get k : ℝ) / 2 ^ 30 * (S.get l / 2 ^ 30) - ((V.get k : ℝ) / 2 ^ 30 * (S.get l / 2 ^ 30) + V.get l / 2 ^ 30 * (S.get k / 2 ^ 30))
        = ((S.get k : ℝ) * S.get l - (V.get k * S.get l + V.get l * S.get k)) / 2 ^ 60 := by ring
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  refine h2.trans (le_of_eq ?_)
  unfold mix; ring

/-! ### Lower bounds -/

/-- Rounding down. -/
lemma floor_le (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ a / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]; exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma tangent_le (y c : ℕ) : (tangent y c : ℝ) / 2 ^ 40 ≤ (y / 2 ^ 30 : ℝ) ^ 2 * (3 - 2 * (y / 2 ^ 30) * (c / 2 ^ 30)) := by
  have h := floor_le (((y * y : ℕ) : ℤ) * (0x3000000000000000 - (2 * y * c : ℕ))) 0x100000000000000000000 (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  push_cast; ring

/-- Numbers at the corners that may be negative. -/
noncomputable def IThree.real (x : IThree) (u : ℝ) : Fin 3 → ℝ := ![x.a / u, x.b / u, x.c / u]

lemma powTangent_le (m τ : ℕ) (l : ℤ) : (powTangent (m + 2) τ l : ℝ) / 2 ^ 40 ≤ (τ / 2 ^ 30 : ℝ) ^ (m + 1) * ((m + 2) * (l / 2 ^ 30) - (m + 1) * (τ / 2 ^ 30)) := by
  have h := floor_le (((τ ^ (m + 1) : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) * l - (((m + 1) * τ : ℕ) : ℤ))) ((2 ^ (30 * (m + 2) - 40) : ℕ) : ℤ) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  have h2 : ((2 ^ (30 * (m + 2) - 40) : ℕ) : ℝ) * 2 ^ 40 = (2 ^ 30) ^ (m + 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_mul, show 30 * (m + 2) - 40 + 40 = 30 * (m + 2) by omega]
  have h3 : ((((2 ^ (30 * (m + 2) - 40) : ℕ) : ℤ)) : ℝ) = (2 ^ 30) ^ (m + 2) / 2 ^ 40 := by rw [eq_div_iff (by positivity)]; exact_mod_cast h2
  rw [h3]
  push_cast
  rw [div_pow]
  field_simp
  ring

lemma tanTangent_le {β : ℕ} (hβ : β ≤ 0x40000000) (α v : ℕ) : (tanTangent β α v : ℝ) / 2 ^ 30 ≤ α / 2 ^ 30 - (1 - β / 2 ^ 30) * (v / 2 ^ 30) := by
  have h := floor_le (((0x40000000 * α : ℕ) : ℤ) - (((0x40000000 - β) * v : ℕ) : ℤ)) 0x40000000 (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  push_cast [Nat.cast_sub hβ]
  ring

/-- The bound for the disc of a chain with the radius `t ^ (m + 2)` squared or not, from bounds `l` for `t`. -/
lemma pow_bound (hw : IsWeight w) {t : ℝ} (ht : 0 ≤ t) (m τ : ℕ) {l : IThree} (hl : mix w (l.real (2 ^ 30)) ≤ t) :
    mix w (IThree.real ⟨powTangent (m + 2) τ l.a, powTangent (m + 2) τ l.b, powTangent (m + 2) τ l.c⟩ (2 ^ 40)) ≤ t ^ (m + 2) := by
  refine le_trans ?_ (pow_ge_tangent ht (τ := τ / 2 ^ 30) (by positivity) m)
  have h1 : mix w (IThree.real ⟨powTangent (m + 2) τ l.a, powTangent (m + 2) τ l.b, powTangent (m + 2) τ l.c⟩ (2 ^ 40))
      ≤ mix w fun k => (τ / 2 ^ 30 : ℝ) ^ (m + 1) * ((m + 2) * l.real (2 ^ 30) k - (m + 1) * (τ / 2 ^ 30)) := hw.mix_le fun k => by
    fin_cases k
    exacts [powTangent_le m τ l.a, powTangent_le m τ l.b, powTangent_le m τ l.c]
  refine h1.trans ?_
  rw [mix_smul, mix_sub, mix_smul, hw.mix_const]
  have : (0 : ℝ) ≤ (τ / 2 ^ 30 : ℝ) ^ (m + 1) := by positivity
  gcongr

/-- The bound for a disc from a bound for its curvature. -/
lemma tangent_bound (hw : IsWeight w) {r : ℝ} (hr : 0 < r) {c : Three} (hc : Ub w (1 / r) c) (y : ℕ) : mix w (IThree.real ⟨tangent y c.a, tangent y c.b, tangent y c.c⟩ (2 ^ 40)) ≤ r ^ 2 := by
  refine le_trans ?_ (sq_ge_tangent hr (y := y / 2 ^ 30) (by positivity) hc)
  have h1 : mix w (IThree.real ⟨tangent y c.a, tangent y c.b, tangent y c.c⟩ (2 ^ 40)) ≤ mix w fun k => (y / 2 ^ 30 : ℝ) ^ 2 * (3 - 2 * (y / 2 ^ 30) * c.real (2 ^ 30) k) := hw.mix_le fun k => by
    fin_cases k
    exacts [tangent_le y c.a, tangent_le y c.b, tangent_le y c.c]
  refine h1.trans (le_of_eq ?_)
  rw [mix_smul, mix_sub, mix_smul, hw.mix_const]

end Check

end Cores

end Malfatti
