import Modules.Cores.Packed.Checks
import Modules.Cores.GrowSound2

/-!
# Discs between the corners

`grow_node`: the discs at the corners of a cell reach an outer node, and the sum of the mixed terms, with growth, is large enough for every pair of corners. Then the mean of the discs, with a radius that is larger by the
bump of the growth, reaches the node for every shape in the cell.
-/

namespace Malfatti

namespace Cores

/-- **A node that moves**, in the polar form: `H k l` is the condition for the shape at the corner `k` and the disc at the corner `l`. -/
lemma IsWeight.node_polar {w : Fin 3 → ℝ} (hw : IsWeight w) {p q A B C D σ η e : Fin 3 → ℝ} {α β c m κ : ℝ} {H : Fin 3 → Fin 3 → ℝ} (hH : ∀ k l, H k l = p k ^ 2 * A l + q k * B l + p k * C l + D l)
    (h : ∀ k, H k k ≤ 0) (hκ₀ : 0 ≤ α * mix w (fun k => p k ^ 2) + β * mix w q) (hκ : ∀ k, α * p k ^ 2 + β * q k ≤ κ)
    (hm : -m ≤ mix w A - α * bump w σ) (hη : ∀ i, -σ i ≤ η i) (hη₀ : ∀ i, 0 ≤ η i)
    (he : ∀ i, (![H 0 1 + H 1 0, H 0 2 + H 2 0, H 1 2 + H 2 1] : Fin 3 → ℝ) i + cov p p i * m + κ * η i ≤ c * e i) :
    mix w p ^ 2 * (mix w A - α * bump w σ) + mix w q * (mix w B - β * bump w σ) + mix w p * mix w C + mix w D ≤ c * bump w e := by
  set K := α * mix w (fun k => p k ^ 2) + β * mix w q with hK
  have hKκ : K ≤ κ := by
    have : K = mix w fun k => α * p k ^ 2 + β * q k := by rw [mix_add, mix_smul, mix_smul]
    rw [this]; exact hw.mix_le_const hκ
  have hpp : ∀ i, 0 ≤ cov p p i := fun i => by fin_cases i <;> simp [mul_self_nonneg]
  have id4 := hw.mix_sq p
  have hsum := hw.sum
  -- the double sum
  have hdouble : mix w (fun k => p k ^ 2) * mix w A + mix w q * mix w B + mix w p * mix w C + mix w D
      = w 0 ^ 2 * H 0 0 + w 1 ^ 2 * H 1 1 + w 2 ^ 2 * H 2 2 + bump w ![H 0 1 + H 1 0, H 0 2 + H 2 0, H 1 2 + H 2 1] := by
    have h2 : w 2 = 1 - w 0 - w 1 := by linarith
    simp only [hH, mix, bump, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2]; ring
  have hdiag : w 0 ^ 2 * H 0 0 + w 1 ^ 2 * H 1 1 + w 2 ^ 2 * H 2 2 ≤ 0 := by
    have := fun k => mul_nonneg (sq_nonneg (w k)) (neg_nonneg.2 (h k))
    linarith [this 0, this 1, this 2]
  have b1 : -(bump w (cov p p) * (mix w A - α * bump w σ)) ≤ bump w fun i => cov p p i * m := by
    have : bump w (fun i => cov p p i * m) = bump w (cov p p) * m := by unfold bump; ring
    rw [this]; nlinarith [hw.bump_nonneg hpp]
  have b2 : -(K * bump w σ) ≤ bump w fun i => κ * η i := by
    have : -(K * bump w σ) = bump w fun i => K * (-σ i) := by unfold bump; ring
    rw [this]
    exact hw.bump_le fun i => (mul_le_mul_of_nonneg_left (hη i) hκ₀).trans (mul_le_mul_of_nonneg_right hKκ (hη₀ i))
  have b3 := hw.bump_le he
  have b4 : (bump w fun i => (![H 0 1 + H 1 0, H 0 2 + H 2 0, H 1 2 + H 2 1] : Fin 3 → ℝ) i + cov p p i * m + κ * η i)
      = bump w ![H 0 1 + H 1 0, H 0 2 + H 2 0, H 1 2 + H 2 1] + bump w (fun i => cov p p i * m) + bump w (fun i => κ * η i) := by unfold bump; ring
  have b5 : (bump w fun i => c * e i) = c * bump w e := bump_smul w e c
  rw [b4, b5] at b3
  have : mix w p ^ 2 * (mix w A - α * bump w σ) + mix w q * (mix w B - β * bump w σ) + mix w p * mix w C + mix w D
      = (mix w (fun k => p k ^ 2) * mix w A + mix w q * mix w B + mix w p * mix w C + mix w D) - bump w (cov p p) * (mix w A - α * bump w σ) - K * bump w σ := by
    rw [hK, id4]; ring
  rw [this, hdouble]; linarith

namespace Packed

open Check (Three)

variable {w : Fin 3 → ℝ} {m : ℕ}

/-- The disc `i` in the coordinates of `Check`. -/
def discAt (m D i : ℕ) : IDisc := ⟨X m D (i + 3), Y m D (i + 3), R m D (i + 3)⟩

/-- `S` for the coordinates of `Check`, from the number in the shape. -/
lemma S_cast {D v : ℕ} (h : X m D v * X m D v + Y m D v * Y m D v = S m D v + R m D v * R m D v) : (S m D v : ℝ) = (X m D v : ℝ) ^ 2 + (Y m D v : ℝ) ^ 2 - (R m D v : ℝ) ^ 2 := by
  have : ((X m D v * X m D v + Y m D v * Y m D v : ℕ) : ℝ) = ((S m D v + R m D v * R m D v : ℕ) : ℝ) := by rw [h]
  push_cast at this; linarith

/-! ### The conditions as real numbers

`cond K u p q x y r S` is the condition `Reach` for the disc `(x, y, r)`, with `S = x² + y² - r²`, as a function that is linear in `(x, y, r, S)`. -/

/-- The condition for the outer node `u`: this is not positive. -/
def cond (K : Kind) (u : ℕ) (p q x y r s : ℝ) : ℝ :=
  match K, u with
  | .triangle, 0 => y - r
  | .corner, 0 => p ^ 2 * s + 2 * (y - r)
  | .gap, 0 => p * s + 2 * (y - r)
  | .gap, 1 => s - 2 * y - 2 * r
  | _, 1 => q ^ 2 * (y - r) - 2 * q * x - (r + y - 2)
  | .gap, _ => (q ^ 2 - p) * s + 2 * p * (y - r) + 4 * q * x - 2 * (r + y - 2)
  | _, _ => p ^ 2 * (y - r) + 2 * p * x - (r + y - 2)

/-- The unit of the condition `lin`. -/
def unit (K : Kind) (u : ℕ) : ℝ :=
  match K, u with
  | .triangle, 0 => 2 ^ 20
  | .gap, 1 => 2 ^ 40
  | _, 0 => 2 ^ 72
  | .gap, _ => 2 ^ 72
  | _, _ => 2 ^ 52

/-- The integer condition is the real one. -/
lemma lin_cast (K : Kind) (a : Param) {u : ℕ} (hu : u < 3) {D i : ℕ} (h : X m D (i + 3) * X m D (i + 3) + Y m D (i + 3) * Y m D (i + 3) = S m D (i + 3) + R m D (i + 3) * R m D (i + 3)) :
    (((lin K a u).at m D (i + 3) : ℤ) : ℝ) = -(unit K u * cond K u a.P a.Q (discAt m D i).X (discAt m D i).Y (discAt m D i).R (discAt m D i).S) := by
  have hS := S_cast h
  interval_cases u <;> cases K <;> simp only [lin, Lin.at, unit, cond, IDisc.S, IDisc.X, IDisc.Y, IDisc.R, Param.P, Param.Q, discAt] <;> push_cast <;> rw [hS] <;> ring

lemma reach_iff (K : Kind) {u : ℕ} (hu : u < 3) (p q x y r : ℝ) : Reach K p q u x y r ↔ cond K u p q x y r (x ^ 2 + y ^ 2 - r ^ 2) ≤ 0 := by
  interval_cases u <;> cases K <;> simp only [Reach, cond] <;> constructor <;> intro h <;> linarith

/-! ### The nodes, one by one

`p`, `q`, `x`, `y`, `r` are the numbers at the corners, `s` is `x² + y² - r²`. `m` is a bound for how far the discs are below the line `y = 0`. -/

variable {p q x y r s e η : Fin 3 → ℝ} {c g l κ : ℝ}

/-- The mixed terms for the pairs of corners. -/
def polar (H : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ := ![H 0 1 + H 1 0, H 0 2 + H 2 0, H 1 2 + H 2 1]

/-- `S` for the mean disc. -/
lemma mean_S' (hw : IsWeight w) (x y r : Fin 3 → ℝ) :
    mix w x ^ 2 + mix w y ^ 2 - mix w r ^ 2 = mix w (fun k => x k ^ 2 + y k ^ 2 - r k ^ 2) - 1 * bump w fun i => cov x x i + cov y y i - cov r r i := by
  rw [hw.mix_sq, hw.mix_sq, hw.mix_sq]
  simp only [mix, bump]; ring

lemma mean_S_ge (hw : IsWeight w) (hl : 0 ≤ l) (hr : ∀ k, 0 ≤ r k) (hr4 : ∀ k, r k ≤ 4) (hy : ∀ k, r k - y k ≤ l) : -(8 * l) ≤ mix w x ^ 2 + mix w y ^ 2 - mix w r ^ 2 := by
  have h1 : 0 ≤ mix w r := hw.le_mix hr
  have h2 : mix w r ≤ 4 := hw.mix_le_const hr4
  have h3 : mix w r - mix w y ≤ l := by rw [← mix_sub]; exact hw.mix_le_const hy
  have h4 := sq_nonneg (mix w x)
  rcases le_total (mix w r) (mix w y) with h | h
  · nlinarith
  · rcases le_total 0 (mix w r + mix w y) with h5 | h5
    · nlinarith [mul_le_mul h3 (show mix w r + mix w y ≤ 8 by linarith) h5 hl]
    · nlinarith

/-- A side: on the right for `t = -1`, on the left for `t = 1`; `q` is the tangent. -/
lemma side_polar (hw : IsWeight w) {t : ℝ} (h : ∀ k, q k ^ 2 * (y k - r k) + t * (2 * q k * x k) - (r k + y k - 2) ≤ 0) (hy : ∀ k, r k - y k ≤ l) (hc : ∀ k, c ≤ 1 + q k ^ 2) (hq : ∀ k, 0 ≤ q k) (hc1 : 1 ≤ c)
    (he : ∀ i, polar (fun k l => q k ^ 2 * (y l - r l) + t * (2 * q k * x l) - (r l + y l - 2)) i + cov q q i * l ≤ c * e i) (hg : bump w e ≤ g) (hg0 : 0 ≤ g) :
    mix w q ^ 2 * (mix w y - (mix w r + g)) + t * (2 * mix w q * mix w x) - (mix w r + g + mix w y - 2) ≤ 0 := by
  have h1 := hw.node_polar (p := q) (q := fun _ => 0) (A := fun k => y k - r k) (B := fun _ => 0) (C := fun k => t * (2 * x k)) (D := fun k => 2 - r k - y k) (σ := fun _ => 0) (η := fun _ => 0) (e := e)
    (α := 0) (β := 0) (c := c) (m := l) (κ := 0) (H := fun k l => q k ^ 2 * (y l - r l) + t * (2 * q k * x l) - (r l + y l - 2)) (fun k l => by ring) h (by simp) (by simp)
    (by
      have := hw.le_mix (x := fun k => y k - r k) (c := -l) fun k => by have := hy k; linarith
      simpa using this) (by simp) (by simp) (fun i => by have := he i; simpa [polar] using this)
  have e1 : mix w (fun k => y k - r k) = mix w y - mix w r := mix_sub w y r
  have e2 : mix w (fun k => t * (2 * x k)) = t * (2 * mix w x) := by unfold mix; ring
  have e3 : mix w (fun k => 2 - r k - y k) = 2 - mix w r - mix w y := by rw [mix_sub, mix_sub, hw.mix_const]
  have e4 : mix w (fun _ : Fin 3 => (0 : ℝ)) = 0 := hw.mix_const 0
  rw [e1, e2, e3, e4] at h1
  -- the smallest tangent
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

/-- The disc at the bottom with curvature `p²`. -/
lemma bottom_sq_polar (hw : IsWeight w) (hs : ∀ k, s k = x k ^ 2 + y k ^ 2 - r k ^ 2) (h : ∀ k, p k ^ 2 * s k + 2 * (y k - r k) ≤ 0) (hl : 0 ≤ l) (hr : ∀ k, 0 ≤ r k) (hr4 : ∀ k, r k ≤ 4) (hy : ∀ k, r k - y k ≤ l)
    (hκ : ∀ k, p k ^ 2 ≤ κ) (hη : ∀ i, -(cov x x i + cov y y i - cov r r i) ≤ η i) (hη₀ : ∀ i, 0 ≤ η i)
    (he : ∀ i, polar (fun k l => p k ^ 2 * s l + 2 * (y l - r l)) i + cov p p i * (8 * l) + κ * η i ≤ 2 * e i) (hg : bump w e ≤ g) (hg0 : 0 ≤ g) :
    mix w p ^ 2 * (mix w x ^ 2 + mix w y ^ 2 - (mix w r + g) ^ 2) + 2 * (mix w y - (mix w r + g)) ≤ 0 := by
  obtain rfl : s = fun k => x k ^ 2 + y k ^ 2 - r k ^ 2 := funext hs
  have hS := mean_S' hw x y r
  have h1 := hw.node_polar (p := p) (q := fun _ => 0) (A := fun k => x k ^ 2 + y k ^ 2 - r k ^ 2) (B := fun _ => 0) (C := fun _ => 0) (D := fun k => 2 * (y k - r k)) (σ := fun i => cov x x i + cov y y i - cov r r i) (η := η) (e := e)
    (α := 1) (β := 0) (c := 2) (m := 8 * l) (κ := κ) (H := fun k l => p k ^ 2 * (x l ^ 2 + y l ^ 2 - r l ^ 2) + 2 * (y l - r l)) (fun k l => by ring) h
    (by have := hw.le_mix (x := fun k => p k ^ 2) (c := 0) (fun k => sq_nonneg _); linarith) (fun k => by have := hκ k; linarith)
    (by rw [← hS]; exact mean_S_ge hw hl hr hr4 hy) hη hη₀ he
  have hR : 0 ≤ mix w r := hw.le_mix hr
  have e1 : mix w (fun k => 2 * (y k - r k)) = 2 * (mix w y - mix w r) := by unfold mix; ring
  rw [← hS, e1, hw.mix_const] at h1
  have h2 : 0 ≤ mix w p ^ 2 * (2 * mix w r * g + g ^ 2) := by positivity
  linarith

/-- The disc at the bottom with curvature `p`. -/
lemma bottom_lin_polar (hw : IsWeight w) (hs : ∀ k, s k = x k ^ 2 + y k ^ 2 - r k ^ 2) (h : ∀ k, p k * s k + 2 * (y k - r k) ≤ 0) (hp : ∀ k, 0 ≤ p k) (hr : ∀ k, 0 ≤ r k)
    (hκ : ∀ k, p k ≤ κ) (hη : ∀ i, -(cov x x i + cov y y i - cov r r i) ≤ η i) (hη₀ : ∀ i, 0 ≤ η i)
    (he : ∀ i, polar (fun k l => p k * s l + 2 * (y l - r l)) i + κ * η i ≤ 2 * e i) (hg : bump w e ≤ g) (hg0 : 0 ≤ g) :
    mix w p * (mix w x ^ 2 + mix w y ^ 2 - (mix w r + g) ^ 2) + 2 * (mix w y - (mix w r + g)) ≤ 0 := by
  obtain rfl : s = fun k => x k ^ 2 + y k ^ 2 - r k ^ 2 := funext hs
  have hS := mean_S' hw x y r
  have hP : 0 ≤ mix w p := hw.le_mix hp
  have h1 := hw.node_polar (p := fun _ => 0) (q := p) (A := fun _ => 0) (B := fun k => x k ^ 2 + y k ^ 2 - r k ^ 2) (C := fun _ => 0) (D := fun k => 2 * (y k - r k)) (σ := fun i => cov x x i + cov y y i - cov r r i) (η := η) (e := e)
    (α := 0) (β := 1) (c := 2) (m := 0) (κ := κ) (H := fun k l => p k * (x l ^ 2 + y l ^ 2 - r l ^ 2) + 2 * (y l - r l)) (fun k l => by ring) h
    (by linarith) (fun k => by have := hκ k; linarith) (by rw [hw.mix_const]; linarith) hη hη₀ (fun i => by have := he i; simpa [polar] using this)
  have hR : 0 ≤ mix w r := hw.le_mix hr
  have e1 : mix w (fun k => 2 * (y k - r k)) = 2 * (mix w y - mix w r) := by unfold mix; ring
  rw [← hS, e1, hw.mix_const] at h1
  have h2 : 0 ≤ mix w p * (2 * mix w r * g + g ^ 2) := by positivity
  linarith

/-- The node `2` of a gap. -/
lemma third_polar (hw : IsWeight w) (hs : ∀ k, s k = x k ^ 2 + y k ^ 2 - r k ^ 2) (h : ∀ k, (q k ^ 2 - p k) * s k + 2 * p k * (y k - r k) + 4 * q k * x k - 2 * (r k + y k - 2) ≤ 0)
    (hl : 0 ≤ l) (hp : ∀ k, 0 ≤ p k) (hr : ∀ k, 0 ≤ r k) (hr4 : ∀ k, r k ≤ 4) (hy : ∀ k, r k - y k ≤ l) (hpq : mix w p ≤ mix w q ^ 2)
    (hκ : ∀ k, q k ^ 2 - p k ≤ κ) (hη : ∀ i, -(cov x x i + cov y y i - cov r r i) ≤ η i) (hη₀ : ∀ i, 0 ≤ η i)
    (he : ∀ i, polar (fun k l => (q k ^ 2 - p k) * s l + 2 * p k * (y l - r l) + 4 * q k * x l - 2 * (r l + y l - 2)) i + cov q q i * (8 * l) + κ * η i ≤ 2 * e i) (hg : bump w e ≤ g) (hg0 : 0 ≤ g) :
    (mix w q ^ 2 - mix w p) * (mix w x ^ 2 + mix w y ^ 2 - (mix w r + g) ^ 2) + 2 * mix w p * (mix w y - (mix w r + g)) + 4 * mix w q * mix w x - 2 * (mix w r + g + mix w y - 2) ≤ 0 := by
  obtain rfl : s = fun k => x k ^ 2 + y k ^ 2 - r k ^ 2 := funext hs
  have hS := mean_S' hw x y r
  have hP : 0 ≤ mix w p := hw.le_mix hp
  have hR : 0 ≤ mix w r := hw.le_mix hr
  have h1 := hw.node_polar (p := q) (q := p) (A := fun k => x k ^ 2 + y k ^ 2 - r k ^ 2) (B := fun k => 2 * (y k - r k) - (x k ^ 2 + y k ^ 2 - r k ^ 2)) (C := fun k => 4 * x k) (D := fun k => -(2 * (r k + y k - 2)))
    (σ := fun i => cov x x i + cov y y i - cov r r i) (η := η) (e := e) (α := 1) (β := -1) (c := 2) (m := 8 * l) (κ := κ)
    (H := fun k l => (q k ^ 2 - p k) * (x l ^ 2 + y l ^ 2 - r l ^ 2) + 2 * p k * (y l - r l) + 4 * q k * x l - 2 * (r l + y l - 2)) (fun k l => by ring) h
    (by
      have h3 := hw.mix_sq q
      have h4 := hw.bump_nonneg (e := cov q q) fun i => by fin_cases i <;> simp [mul_self_nonneg]
      linarith) (fun k => by have := hκ k; linarith) (by rw [← hS]; exact mean_S_ge hw hl hr hr4 hy) hη hη₀ he
  have e1 : mix w (fun k => -(2 * (r k + y k - 2))) = -(2 * (mix w r + mix w y - 2)) := by have := hw.sum; unfold mix; linear_combination 4 * this
  have e2 : mix w (fun k => 2 * (y k - r k) - (x k ^ 2 + y k ^ 2 - r k ^ 2)) = 2 * (mix w y - mix w r) - mix w (fun k => x k ^ 2 + y k ^ 2 - r k ^ 2) := by unfold mix; ring
  have e3 : mix w (fun k => 4 * x k) = 4 * mix w x := by unfold mix; ring
  rw [e1, e2, e3] at h1
  have h2 : 0 ≤ (mix w q ^ 2 - mix w p) * (2 * mix w r * g + g ^ 2) := mul_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ mix w p * g := mul_nonneg hP hg0
  have h4 : (bump w fun i => cov x x i + cov y y i - cov r r i) = mix w (fun k => x k ^ 2 + y k ^ 2 - r k ^ 2) - (mix w x ^ 2 + mix w y ^ 2 - mix w r ^ 2) := by linarith
  rw [h4] at h1
  linarith

/-! ### The integers of a cell -/

/-- The pairs `01`, `02`, `12` of corners. -/
def fst : Fin 3 → Fin 3 := ![0, 0, 1]
def snd : Fin 3 → Fin 3 := ![1, 2, 2]

lemma polar_apply (H : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : polar H i = H (fst i) (snd i) + H (snd i) (fst i) := by fin_cases i <;> rfl
lemma cov_apply (x y : Fin 3 → ℝ) (i : Fin 3) : cov x y i = (x (fst i) - x (snd i)) * (y (fst i) - y (snd i)) := by fin_cases i <;> rfl

/-- What the tests say for the disc `v` and the outer node `u`. -/
structure PairOK (K : Kind) (J : Job) (low : ℕ) (a : Fin 3 → Param) (D : Fin 3 → ℕ) (ε : Fin 3 → ℕ) (g : Fin 3 → Three) (u v : ℕ) : Prop where
  grow : ∀ i, (fixAt K (need K (a 0) (a 1) (a 2)) low (ε i) (a (fst i)) (a (snd i)) u : ℤ)
    ≤ (lin K (a (fst i)) u).at J.m (D (snd i)) v + (lin K (a (snd i)) u).at J.m (D (fst i)) v + growthAt (need K (a 0) (a 1) (a 2)) (g i) u
  apart : ∀ i, Curved K J v → 2 * (X J.m (D (fst i)) v * X J.m (D (snd i)) v + Y J.m (D (fst i)) v * Y J.m (D (snd i)) v)
    ≤ S J.m (D (fst i)) v + S J.m (D (snd i)) v + 2 * (R J.m (D (fst i)) v * R J.m (D (snd i)) v) + ε i

lemma max2_le (a b : ℕ) : a ≤ max2 a b ∧ b ≤ max2 a b := by
  unfold max2
  rcases h : Nat.ble a b with _ | _
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact Bool.noConfusion h
    exact ⟨le_rfl, show b ≤ a by omega⟩
  · exact ⟨Nat.le_of_ble_eq_true h, le_rfl⟩

lemma le_min2 (a b : ℕ) : min2 a b ≤ a ∧ min2 a b ≤ b := by
  unfold min2
  rcases h : Nat.ble a b with _ | _
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact Bool.noConfusion h
    exact ⟨show b ≤ a by omega, le_rfl⟩
  · exact ⟨le_rfl, Nat.le_of_ble_eq_true h⟩

lemma le_max3' (f : Fin 3 → ℕ) (k : Fin 3) : f k ≤ max3 (f 0) (f 1) (f 2) := by
  have h1 := max2_le (f 0) (max2 (f 1) (f 2))
  have h2 := max2_le (f 1) (f 2)
  fin_cases k
  exacts [h1.1, h2.1.trans h1.2, h2.2.trans h1.2]

lemma min3_le' (f : Fin 3 → ℕ) (k : Fin 3) : min3 (f 0) (f 1) (f 2) ≤ f k := by
  have h1 := le_min2 (f 0) (min2 (f 1) (f 2))
  have h2 := le_min2 (f 1) (f 2)
  fin_cases k
  exacts [h1.1, h1.2.trans h2.1, h1.2.trans h2.2]

lemma gap_cast (a b : ℕ) : (gap a b : ℝ) = ((a : ℝ) - b) ^ 2 := by
  have h : gap a b = a * a + b * b - 2 * a * b := rfl
  have h2 : 2 * a * b ≤ a * a + b * b := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  rw [h, Nat.cast_sub h2]; push_cast; ring

section
variable {K : Kind} {J : Job} {low : ℕ} {a : Fin 3 → Param} {D ε : Fin 3 → ℕ} {gs : Fin 3 → Three}

/-- The growth in real units. -/
noncomputable def growthR (gs : Fin 3 → Three) (u : ℕ) (i : Fin 3) : ℝ := (dig3 (gs i).a (gs i).b (gs i).c u : ℝ) / 2 ^ 20

/-- **Between the corners** the discs reach their outer nodes. -/
theorem grow_node (hw : IsWeight w) (hS : ∀ k, ShapeOK K J low (a k) (D k)) {u i : ℕ} (hu : u < 3) (hi : i < J.m) (hb : J.all.testBit (place J.m u (i + 3)) = true)
    (hP : PairOK K J low a D ε gs u (i + 3)) (hpq : K = .gap → mix w (fun k => (a k).P) ≤ mix w (fun k => (a k).Q) ^ 2) (hg : bump w (growthR gs u) ≤ g) (hg0 : 0 ≤ g) :
    Reach K (mix w fun k => (a k).P) (mix w fun k => (a k).Q) u (mix w fun k => (discAt J.m (D k) i).X) (mix w fun k => (discAt J.m (D k) i).Y) (mix w (fun k => (discAt J.m (D k) i).R) + g) := by
  have hv : IsDisc J.m (i + 3) := ⟨by omega, by omega⟩
  set d : Fin 3 → IDisc := fun k => discAt J.m (D k) i with hd
  -- the conditions at the corners
  have h0 : ∀ k, cond K u (a k).P (a k).Q (d k).X (d k).Y (d k).R (d k).S ≤ 0 := fun k => by
    have h1 := (hS k).node u hu _ hv hb
    have h2 := lin_cast K (a k) hu ((hS k).sq (i + 3))
    have h3 : (0 : ℝ) ≤ (((lin K (a k) u).at J.m (D k) (i + 3) : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h2] at h3
    have h4 : 0 < unit K u := by unfold unit; split <;> positivity
    exact not_lt.1 fun h5 => absurd (mul_pos h4 h5) (by linarith)
  -- and for the pairs of corners
  have hp : ∀ i, (fixAt K (need K (a 0) (a 1) (a 2)) low (ε i) (a (fst i)) (a (snd i)) u : ℝ) + unit K u * polar (fun k l => cond K u (a k).P (a k).Q (d l).X (d l).Y (d l).R (d l).S) i
      ≤ growthAt (need K (a 0) (a 1) (a 2)) (gs i) u := fun i => by
    have h1 := hP.grow i
    have h2 : (((fixAt K (need K (a 0) (a 1) (a 2)) low (ε i) (a (fst i)) (a (snd i)) u : ℤ)) : ℝ) ≤ _ := Int.cast_le.2 h1
    rw [Int.cast_add, Int.cast_add, lin_cast K _ hu ((hS _).sq _), lin_cast K _ hu ((hS _).sq _)] at h2
    rw [polar_apply]
    push_cast at h2
    linarith
  have hr : ∀ k, 0 ≤ (d k).R := fun k => (d k).R_nonneg
  have hr4 : ∀ k, (d k).R ≤ 4 := fun k => by
    have h1 : ((R J.m (D k) (i + 3) : ℕ) : ℝ) ≤ (2 ^ 22 : ℕ) := by exact_mod_cast (R_lt J.m (D k) (i + 3)).le
    show ((R J.m (D k) (i + 3) : ℕ) : ℝ) / 2 ^ 20 ≤ 4
    rw [div_le_iff₀ (by positivity)]; push_cast at h1; linarith
  have hy : ∀ k, (d k).R - (d k).Y ≤ (low : ℝ) / 2 ^ 20 := fun k => by
    have h1 : ((R J.m (D k) (i + 3) + 2 ^ 22 : ℕ) : ℝ) ≤ (Y J.m (D k) (i + 3) + low : ℕ) := by exact_mod_cast (hS k).low _ hv
    show ((R J.m (D k) (i + 3) : ℕ) : ℝ) / 2 ^ 20 - (((Y J.m (D k) (i + 3) : ℕ) : ℝ) / 2 ^ 20 - 4) ≤ _
    push_cast at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  have hl : (0 : ℝ) ≤ (low : ℝ) / 2 ^ 20 := by positivity
  have hη : Curved K J (i + 3) → ∀ i, -(cov (fun k => (d k).X) (fun k => (d k).X) i + cov (fun k => (d k).Y) (fun k => (d k).Y) i - cov (fun k => (d k).R) (fun k => (d k).R) i) ≤ (ε i : ℝ) / 2 ^ 40 := fun hc j => by
    have h1 : ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.2 (hP.apart j hc)
    push_cast at h1
    rw [S_cast ((hS (fst j)).sq _), S_cast ((hS (snd j)).sq _)] at h1
    simp only [cov_apply, hd, discAt, IDisc.X, IDisc.Y, IDisc.R]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hη₀ : ∀ i, (0 : ℝ) ≤ (ε i : ℝ) / 2 ^ 40 := fun i => by positivity
  -- a side
  have side : ∀ (t : ℝ) (q : Fin 3 → ℕ), (∀ k, ((q k : ℝ) / 2 ^ 16) ^ 2 * ((d k).Y - (d k).R) + t * (2 * ((q k : ℝ) / 2 ^ 16) * (d k).X) - ((d k).R + (d k).Y - 2) ≤ 0) →
      (∀ i, ((low * gap (q (fst i)) (q (snd i)) : ℕ) : ℝ) + 2 ^ 52 * polar (fun k l => ((q k : ℝ) / 2 ^ 16) ^ 2 * ((d l).Y - (d l).R) + t * (2 * ((q k : ℝ) / 2 ^ 16) * (d l).X) - ((d l).R + (d l).Y - 2)) i
        ≤ ((least (q 0) (q 1) (q 2) : ℕ) : ℝ) * (growthR gs u i * 2 ^ 20)) →
      mix w (fun k => (q k : ℝ) / 2 ^ 16) ^ 2 * (mix w (fun k => (d k).Y) - (mix w (fun k => (d k).R) + g)) + t * (2 * mix w (fun k => (q k : ℝ) / 2 ^ 16) * mix w fun k => (d k).X)
        - (mix w (fun k => (d k).R) + g + mix w (fun k => (d k).Y) - 2) ≤ 0 := fun t q h1 h2 => by
    have h3 : ((least (q 0) (q 1) (q 2) : ℕ) : ℝ) = 2 ^ 32 + (min3 (q 0) (q 1) (q 2) : ℝ) ^ 2 := by
      have : least (q 0) (q 1) (q 2) = 2 ^ 32 + min3 (q 0) (q 1) (q 2) * min3 (q 0) (q 1) (q 2) := rfl
      rw [this]; push_cast; ring
    refine side_polar hw (l := (low : ℝ) / 2 ^ 20) (c := ((least (q 0) (q 1) (q 2) : ℕ) : ℝ) / 2 ^ 32) (e := growthR gs u) h1 hy (fun k => ?_) (fun k => by positivity) ?_ (fun i => ?_) hg hg0
    · have h4 : ((min3 (q 0) (q 1) (q 2) : ℕ) : ℝ) ≤ q k := by exact_mod_cast min3_le' q k
      have h5 : ((min3 (q 0) (q 1) (q 2) : ℕ) : ℝ) ^ 2 ≤ (q k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      rw [h3, div_le_iff₀ (by positivity)]; linarith
    · rw [h3, le_div_iff₀ (by positivity)]; linarith [sq_nonneg ((min3 (q 0) (q 1) (q 2) : ℕ) : ℝ)]
    · have h4 := h2 i
      rw [Nat.cast_mul, gap_cast] at h4
      rw [cov_apply]
      linarith
  interval_cases u
  · cases K
    · -- the disc at the bottom is a line
      have : mix w (fun k => (d k).Y) ≤ mix w fun k => (d k).R := hw.mix_le fun k => by have := h0 k; simp only [cond] at this; linarith
      simp only [Reach]; linarith
    · refine bottom_sq_polar hw (s := fun k => (d k).S) (l := (low : ℝ) / 2 ^ 20) (κ := ((max3 (a 0).p (a 1).p (a 2).p : ℕ) : ℝ) ^ 2 / 2 ^ 32) (e := growthR gs 0) (fun _ => rfl) h0 hl hr hr4 hy (fun k => ?_) (hη hb) hη₀ (fun i => ?_) hg hg0
      · have h4 : ((a k).p : ℝ) ≤ ((max3 (a 0).p (a 1).p (a 2).p : ℕ) : ℝ) := by exact_mod_cast le_max3' (fun k => (a k).p) k
        have h5 := pow_le_pow_left₀ (by positivity) h4 2
        rw [le_div_iff₀ (by positivity)]; simp only [Param.P]; linarith
      · have h4 := hp i
        have e1 : fixAt .corner (need .corner (a 0) (a 1) (a 2)) low (ε i) (a (fst i)) (a (snd i)) 0
            = 2 ^ 23 * (low * gap (a (fst i)).p (a (snd i)).p) + max3 (a 0).p (a 1).p (a 2).p * max3 (a 0).p (a 1).p (a 2).p * ε i := rfl
        have e2 : growthAt (need .corner (a 0) (a 1) (a 2)) (gs i) 0 = 2 ^ 53 * (gs i).a := rfl
        rw [e1, e2] at h4
        push_cast at h4
        rw [gap_cast] at h4
        simp only [cond, unit] at h4
        simp only [cov_apply, growthR, dig3, ite_true, Param.P] at h4 ⊢
        linarith
    · refine bottom_lin_polar hw (s := fun k => (d k).S) (κ := ((max3 (a 0).p (a 1).p (a 2).p : ℕ) : ℝ) / 2 ^ 16) (e := growthR gs 0) (fun _ => rfl) h0 (fun k => (a k).P_nonneg) hr (fun k => ?_) (hη (.inl hb)) hη₀ (fun i => ?_) hg hg0
      · have h4 : ((a k).p : ℝ) ≤ ((max3 (a 0).p (a 1).p (a 2).p : ℕ) : ℝ) := by exact_mod_cast le_max3' (fun k => (a k).p) k
        simp only [Param.P]; gcongr
      · have h4 := hp i
        have e1 : fixAt .gap (need .gap (a 0) (a 1) (a 2)) low (ε i) (a (fst i)) (a (snd i)) 0 = 2 ^ 16 * max3 (a 0).p (a 1).p (a 2).p * ε i := rfl
        have e2 : growthAt (need .gap (a 0) (a 1) (a 2)) (gs i) 0 = 2 ^ 53 * (gs i).a := rfl
        rw [e1, e2] at h4
        push_cast at h4
        simp only [cond, unit] at h4
        simp only [growthR, dig3, ite_true] at h4 ⊢
        linarith
  · have key : K ≠ .gap → Reach K (mix w fun k => (a k).P) (mix w fun k => (a k).Q) 1 (mix w fun k => (d k).X) (mix w fun k => (d k).Y) (mix w (fun k => (d k).R) + g) := fun hK => by
      have h1 := side (-1) (fun k => (a k).q) (fun k => by
        have := h0 k
        cases K
        · simp only [cond, Param.Q] at this; linarith
        · simp only [cond, Param.Q] at this; linarith
        · exact absurd rfl hK) (fun i => by
        have h4 := hp i
        have e1 : fixAt K (need K (a 0) (a 1) (a 2)) low (ε i) (a (fst i)) (a (snd i)) 1 = low * gap (a (fst i)).q (a (snd i)).q := by cases K; exacts [rfl, rfl, absurd rfl hK]
        have e2 : growthAt (need K (a 0) (a 1) (a 2)) (gs i) 1 = least (a 0).q (a 1).q (a 2).q * (gs i).b := by cases K; exacts [rfl, rfl, absurd rfl hK]
        have e3 : ∀ p q x y r s, cond K 1 p q x y r s = q ^ 2 * (y - r) - 2 * q * x - (r + y - 2) := by cases K; exacts [fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, absurd rfl hK]
        have e4 : unit K 1 = 2 ^ 52 := by cases K; exacts [rfl, rfl, absurd rfl hK]
        have e5 : growthR gs 1 i * 2 ^ 20 = (gs i).b := by simp [growthR, dig3]
        rw [e1, e2, e4, Nat.cast_mul _ (gs i).b] at h4
        simp only [e3] at h4
        rw [e5]
        rw [polar_apply] at h4 ⊢
        simp only [Param.Q] at h4 ⊢
        linarith)
      rw [reach_iff K hu]
      have e3 : ∀ p q x y r s, cond K 1 p q x y r s = q ^ 2 * (y - r) - 2 * q * x - (r + y - 2) := by cases K; exacts [fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, absurd rfl hK]
      rw [e3]
      simp only [Param.Q]
      linarith
    cases K
    · exact key (by simp)
    · exact key (by simp)
    · -- the unit disc
      have h := hw.overlap (x := fun k => (d k).X) (y := fun k => (d k).Y - 1) (ρ := fun k => (d k).R + 1) (fun k => add_nonneg (hr k) zero_le_one)
        (fun k => by have := h0 k; simp only [cond, IDisc.S] at this; linarith) hg0
      have e1 : mix w (fun k => (d k).Y - 1) = mix w (fun k => (d k).Y) - 1 := by rw [mix_sub, hw.mix_const]
      have e2 : mix w (fun k => (d k).R + 1) = mix w (fun k => (d k).R) + 1 := by rw [mix_add, hw.mix_const]
      rw [e1, e2] at h
      simp only [Reach]; linarith
  · have key : K ≠ .gap → Reach K (mix w fun k => (a k).P) (mix w fun k => (a k).Q) 2 (mix w fun k => (d k).X) (mix w fun k => (d k).Y) (mix w (fun k => (d k).R) + g) := fun hK => by
      have e3 : ∀ p q x y r s, cond K 2 p q x y r s = p ^ 2 * (y - r) + 2 * p * x - (r + y - 2) := by cases K; exacts [fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, absurd rfl hK]
      have h1 := side 1 (fun k => (a k).p) (fun k => by
        have := h0 k
        rw [e3] at this
        simp only [Param.P] at this; linarith) (fun i => by
        have h4 := hp i
        have e1 : fixAt K (need K (a 0) (a 1) (a 2)) low (ε i) (a (fst i)) (a (snd i)) 2 = low * gap (a (fst i)).p (a (snd i)).p := by cases K; exacts [rfl, rfl, absurd rfl hK]
        have e2 : growthAt (need K (a 0) (a 1) (a 2)) (gs i) 2 = least (a 0).p (a 1).p (a 2).p * (gs i).c := by cases K; exacts [rfl, rfl, absurd rfl hK]
        have e4 : unit K 2 = 2 ^ 52 := by cases K; exacts [rfl, rfl, absurd rfl hK]
        have e5 : growthR gs 2 i * 2 ^ 20 = (gs i).c := by simp [growthR, dig3]
        rw [e1, e2, e4, Nat.cast_mul _ (gs i).c] at h4
        simp only [e3] at h4
        rw [e5]
        rw [polar_apply] at h4 ⊢
        simp only [Param.P] at h4 ⊢
        linarith)
      rw [reach_iff K hu, e3]
      simp only [Param.P]
      linarith
    cases K
    · exact key (by simp)
    · exact key (by simp)
    · refine third_polar hw (s := fun k => (d k).S) (l := (low : ℝ) / 2 ^ 20) (κ := ((need .gap (a 0) (a 1) (a 2)).κ₂ : ℝ) / 2 ^ 32) (e := growthR gs 2) (fun _ => rfl) h0 hl (fun k => (a k).P_nonneg) hr hr4 hy (hpq rfl) (fun k => ?_)
        (hη (.inr hb)) hη₀ (fun i => ?_) hg hg0
      · have h4 : (a k).q * (a k).q - 2 ^ 16 * (a k).p ≤ (need .gap (a 0) (a 1) (a 2)).κ₂ := le_max3' (fun k => (a k).q * (a k).q - 2 ^ 16 * (a k).p) k
        have h5 : (((a k).q * (a k).q : ℕ) : ℝ) - ((2 ^ 16 * (a k).p : ℕ) : ℝ) ≤ ((need .gap (a 0) (a 1) (a 2)).κ₂ : ℝ) := (Check.le_sub_cast _ _).trans (by exact_mod_cast h4)
        push_cast at h5
        rw [le_div_iff₀ (by positivity)]; simp only [Param.P, Param.Q]; linarith
      · have h4 := hp i
        have e1 : fixAt .gap (need .gap (a 0) (a 1) (a 2)) low (ε i) (a (fst i)) (a (snd i)) 2 = 2 ^ 23 * (low * gap (a (fst i)).q (a (snd i)).q) + (need .gap (a 0) (a 1) (a 2)).κ₂ * ε i := rfl
        have e2 : growthAt (need .gap (a 0) (a 1) (a 2)) (gs i) 2 = 2 ^ 53 * (gs i).c := rfl
        have e5 : growthR gs 2 i * 2 ^ 20 = (gs i).c := by simp [growthR, dig3]
        rw [e1, e2] at h4
        push_cast at h4
        rw [gap_cast, ← e5] at h4
        simp only [cond, unit] at h4
        simp only [cov_apply, Param.Q] at h4 ⊢
        linarith
end

end Packed

end Cores

end Malfatti
