import Modules.Comparison.Config.ApexCheck
import Modules.Basic.Triangle
import Mathlib.Data.Rat.Cast.Order

/-!
# Type 4.042: the core inequality and the soundness of the box checker

**The core inequality.** Let `x, y, z ∈ (0, 1)` with `xy + yz + zx = 1` (a triangle shape; `x`, `y` belong to
the two base corners, `z` to the apex), write `T(t) = 2t/(1 - t²)` and let `α, β, γ, ρ ∈ [0, 1]` (square roots
of the four radii) and `W = (1 - γ²) T(z)` satisfy

* `E1`: `(1 - α²) T(x) + W = 2αγ`  (the base disc `A` touches the apex disc `C`),
* `E2`: `(1 - β²) T(y) + W = 2βγ`  (`B` touches `C`),
* `E3`: `W = (α + β)(γ - ρ)`       (`D` stands between `A` and `B` and touches both),
* `E4`: `u² + v² = (γ² + ρ²)²` with `s = (α - β)(γ - ρ)`, `u = 1 - γ² - (1 - ρ²) cos 4φ_x - s sin 4φ_x`,
  `v = -W - (1 - ρ²) sin 4φ_x + s cos 4φ_x`  (`C` touches `D`),
* `NO`: `αβ ≤ ρ(α + β)`             (`A` and `B` do not overlap).

Then `α⁴ + β⁴ + γ⁴ + ρ⁴ < G` for every `G` above the ten greedy candidates `1 + Σ` chain sums.
These are the hypotheses of `Pt.Valid`; the conclusion is `Pt.Goal`.

**The checker.** `Malfatti.Apex.run` (in `Modules.Comparison.Config.ApexCheck`) replays a bisection tree over boxes in
`(x, y, γ, W)`. This file proves it sound (`sound_closes`): every leaf check implies the goal (or that no valid
point lies in the box). The leaf checks are interval arithmetic with monotone enclosures:

* `z ∈ [zlo, zhi]` from `z (x + y) = 1 - xy`; `W ∈ [Wlo, Whi]` from `W = (1 - γ²) T(z)` and `W ≤ 2γ`;
* `α ∈ [aLo, aHi]`: the function `(1 - a²) T + W - 2aγ` decreases in `a`, so a witness `w` with the right sign at
  the box corner bounds the root (`alpha_lo`, `alpha_hi`); likewise `β`;
* `ρ = γ - W/(α + β)` gives `ρ ∈ [rlo, rhi]`;
* then either the area bound, a contradiction with `NO`, or a sign of `u² + v² - (γ² + ρ²)²`.
-/

namespace Malfatti.Apex

/-! ### The core statement -/

/-- `T(t) = 2t/(1 - t²)`. -/
noncomputable def cot2 (t : ℝ) : ℝ := 2 * t / (1 - t ^ 2)

/-- Chain sums `t⁴ + t⁸ + …` (`n ≤ 3` terms). -/
noncomputable def csR (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => t ^ 4
  | 2 => t ^ 4 + t ^ 8
  | _ => t ^ 4 + t ^ 8 + t ^ 12

/-- A point of the configuration space of type 4.042, with a bound `G` for the greedy area. -/
structure Pt where
  x : ℝ
  y : ℝ
  z : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  ρ : ℝ
  W : ℝ
  G : ℝ

/-- The hypotheses of the core inequality. -/
structure Pt.Valid (p : Pt) : Prop where
  x_pos : 0 < p.x
  x_lt : p.x < 1
  y_pos : 0 < p.y
  y_lt : p.y < 1
  z_pos : 0 < p.z
  z_lt : p.z < 1
  rel : p.x * p.y + p.y * p.z + p.z * p.x = 1
  α_nonneg : 0 ≤ p.α
  α_le : p.α ≤ 1
  β_nonneg : 0 ≤ p.β
  β_le : p.β ≤ 1
  γ_nonneg : 0 ≤ p.γ
  γ_le : p.γ ≤ 1
  ρ_nonneg : 0 ≤ p.ρ
  ρ_le : p.ρ ≤ 1
  hW : p.W = (1 - p.γ ^ 2) * cot2 p.z
  E1 : (1 - p.α ^ 2) * cot2 p.x + p.W = 2 * p.α * p.γ
  E2 : (1 - p.β ^ 2) * cot2 p.y + p.W = 2 * p.β * p.γ
  E3 : p.W = (p.α + p.β) * (p.γ - p.ρ)
  E4 : (1 - p.γ ^ 2 - (1 - p.ρ ^ 2) * cos4 p.x - (p.α - p.β) * (p.γ - p.ρ) * sin4 p.x) ^ 2
      + (-p.W - (1 - p.ρ ^ 2) * sin4 p.x + (p.α - p.β) * (p.γ - p.ρ) * cos4 p.x) ^ 2
      = (p.γ ^ 2 + p.ρ ^ 2) ^ 2
  NO : p.α * p.β ≤ p.ρ * (p.α + p.β)
  G_ge : ∀ a b c : ℕ, a + b + c = 3 → 1 + csR p.x a + csR p.y b + csR p.z c ≤ p.G

/-- The conclusion of the core inequality. -/
def Pt.Goal (p : Pt) : Prop := p.α ^ 4 + p.β ^ 4 + p.γ ^ 4 + p.ρ ^ 4 < p.G

/-- A point lies in a box. -/
def Box.Mem (b : Box) (p : Pt) : Prop :=
  (b.x0 : ℝ) ≤ p.x ∧ p.x ≤ b.x1 ∧ (b.y0 : ℝ) ≤ p.y ∧ p.y ≤ b.y1 ∧
    (b.g0 : ℝ) ≤ p.γ ∧ p.γ ≤ b.g1 ∧ (b.W0 : ℝ) ≤ p.W ∧ p.W ≤ b.W1

/-- The root box `[0,1]³ × [0,2]`. -/
def rootBox : Box := ⟨0, 1, 0, 1, 0, 1, 0, 2⟩

/-! ### Real-number lemmas -/

section Real

lemma cot2_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < cot2 t := by
  unfold cot2
  have : 0 < 1 - t ^ 2 := by nlinarith
  positivity

lemma cot2_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 0 ≤ cot2 t := by
  unfold cot2
  have : 0 < 1 - t ^ 2 := by nlinarith
  positivity

/-- `T` is increasing on `[0, 1)`. -/
lemma cot2_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) : cot2 s ≤ cot2 t := by
  unfold cot2
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have h2 : 0 < 1 - t ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (sub_nonneg.2 hst) (mul_nonneg hs (le_trans hs hst))]

/-- `cos 4φ` decreases on `[0, 1]`. -/
lemma cos4_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : cos4 t ≤ cos4 s := by
  have e : ∀ u : ℝ, cos4 u = 1 - 8 * u ^ 2 / (1 + u ^ 2) ^ 2 := fun u => by
    unfold cos4; field_simp; ring
  rw [e, e]
  have h1 : 0 < (1 + s ^ 2) ^ 2 := by positivity
  have h2 : 0 < (1 + t ^ 2) ^ 2 := by positivity
  have : 8 * s ^ 2 / (1 + s ^ 2) ^ 2 ≤ 8 * t ^ 2 / (1 + t ^ 2) ^ 2 := by
    rw [div_le_div_iff₀ h1 h2]
    -- `t (1 + s²) - s (1 + t²) = (t - s)(1 - st) ≥ 0`
    have hA : 0 ≤ t * (1 + s ^ 2) - s * (1 + t ^ 2) := by
      have : t * (1 + s ^ 2) - s * (1 + t ^ 2) = (t - s) * (1 - s * t) := by ring
      rw [this]; apply mul_nonneg (by linarith); nlinarith
    have hB : 0 ≤ t * (1 + s ^ 2) + s * (1 + t ^ 2) := by
      have : 0 ≤ t := le_trans hs hst
      positivity
    nlinarith [mul_nonneg hA hB]
  linarith

lemma sin4_bounds {x0 x x1 : ℝ} (h0 : 0 ≤ x0) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (h1 : x1 ≤ 1) :
    4 * x0 * (1 - x1 ^ 2) / (1 + x1 ^ 2) ^ 2 ≤ sin4 x ∧
      sin4 x ≤ min 1 (4 * x1 * (1 - x0 ^ 2) / (1 + x0 ^ 2) ^ 2) := by
  have hx : 0 ≤ x := le_trans h0 hx0
  have hsq : x ^ 2 ≤ x1 ^ 2 := pow_le_pow_left₀ hx hx1 2
  have hsq0 : x0 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 hx0 2
  have hd : (1 + x ^ 2) ^ 2 ≤ (1 + x1 ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hd0 : (1 + x0 ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hn : 0 ≤ 1 - x1 ^ 2 := by nlinarith
  unfold sin4
  refine ⟨?_, le_min ?_ ?_⟩
  · calc 4 * x0 * (1 - x1 ^ 2) / (1 + x1 ^ 2) ^ 2 ≤ 4 * x * (1 - x ^ 2) / (1 + x1 ^ 2) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have := mul_le_mul (by linarith : 4 * x0 ≤ 4 * x) (by linarith : 1 - x1 ^ 2 ≤ 1 - x ^ 2) hn
            (by positivity)
          linarith
      _ ≤ 4 * x * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
          apply div_le_div_of_nonneg_left _ (by positivity) hd
          have : 0 ≤ 1 - x ^ 2 := by nlinarith
          positivity
  · rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (x ^ 2 + 2 * x - 1)]
  · calc 4 * x * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 ≤ 4 * x * (1 - x ^ 2) / (1 + x0 ^ 2) ^ 2 := by
          apply div_le_div_of_nonneg_left _ (by positivity) hd0
          have : 0 ≤ 1 - x ^ 2 := by nlinarith
          positivity
      _ ≤ 4 * x1 * (1 - x0 ^ 2) / (1 + x0 ^ 2) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : 0 ≤ 1 - x ^ 2 := by nlinarith
          have := mul_le_mul (by linarith : 4 * x ≤ 4 * x1) (by linarith : 1 - x ^ 2 ≤ 1 - x0 ^ 2) this
            (by linarith)
          linarith

/-- A linear function of `a ∈ [a0, a1]` is at least the smaller endpoint value. -/
lemma lin_lo {a a0 a1 c : ℝ} (h0 : a0 ≤ a) (h1 : a ≤ a1) : min (a0 * c) (a1 * c) ≤ a * c := by
  rcases le_total 0 c with hc | hc
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h0 hc)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right h1 hc)

lemma lin_hi {a a0 a1 c : ℝ} (h0 : a0 ≤ a) (h1 : a ≤ a1) : a * c ≤ max (a0 * c) (a1 * c) := by
  rcases le_total 0 c with hc | hc
  · exact le_trans (mul_le_mul_of_nonneg_right h1 hc) (le_max_right _ _)
  · exact le_trans (mul_le_mul_of_nonpos_right h0 hc) (le_max_left _ _)

/-- Interval multiplication. -/
lemma mul_encl {a a0 a1 c c0 c1 : ℝ} (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (hc0 : c0 ≤ c) (hc1 : c ≤ c1) :
    min (min (a0 * c0) (a0 * c1)) (min (a1 * c0) (a1 * c1)) ≤ a * c ∧
      a * c ≤ max (max (a0 * c0) (a0 * c1)) (max (a1 * c0) (a1 * c1)) := by
  have l1 := lin_lo (c := c) ha0 ha1
  have h1 := lin_hi (c := c) ha0 ha1
  have l2 : min (a0 * c0) (a0 * c1) ≤ a0 * c := by
    have := lin_lo (c := a0) hc0 hc1; simpa [mul_comm] using this
  have l3 : min (a1 * c0) (a1 * c1) ≤ a1 * c := by
    have := lin_lo (c := a1) hc0 hc1; simpa [mul_comm] using this
  have h2 : a0 * c ≤ max (a0 * c0) (a0 * c1) := by
    have := lin_hi (c := a0) hc0 hc1; simpa [mul_comm] using this
  have h3 : a1 * c ≤ max (a1 * c0) (a1 * c1) := by
    have := lin_hi (c := a1) hc0 hc1; simpa [mul_comm] using this
  constructor
  · rcases min_choice (a0 * c) (a1 * c) with h | h <;> rw [h] at l1
    · exact le_trans (min_le_left _ _) (le_trans l2 l1)
    · exact le_trans (min_le_right _ _) (le_trans l3 l1)
  · rcases max_choice (a0 * c) (a1 * c) with h | h <;> rw [h] at h1
    · exact le_trans h1 (le_trans h2 (le_max_left _ _))
    · exact le_trans h1 (le_trans h3 (le_max_right _ _))

lemma absLo_sq {u l h : ℝ} (hl : l ≤ u) (hh : u ≤ h) : max (max l (-h)) 0 ^ 2 ≤ u ^ 2 := by
  rcases le_total 0 u with hu | hu
  · have : max (max l (-h)) 0 ≤ u := max_le (max_le hl (by linarith)) hu
    exact pow_le_pow_left₀ (le_max_right _ _) this 2
  · have : max (max l (-h)) 0 ≤ -u := max_le (max_le (by linarith) (by linarith)) (by linarith)
    have := pow_le_pow_left₀ (le_max_right _ _) this 2
    simpa using this

lemma sq_le_absHi {u l h : ℝ} (hl : l ≤ u) (hh : u ≤ h) : u ^ 2 ≤ max h (-l) ^ 2 := by
  rcases le_total 0 u with hu | hu
  · exact pow_le_pow_left₀ hu (le_trans hh (le_max_left _ _)) 2
  · have := pow_le_pow_left₀ (by linarith : 0 ≤ -u) (le_trans (by linarith : -u ≤ -l) (le_max_right h (-l))) 2
    simpa using this

/-- A certified lower bound for the root of `(1 - a²) T + W = 2aγ`. -/
lemma alpha_lo {T W γ α w Tl Wl g1 : ℝ} (hT : 0 < T) (hTl : Tl ≤ T) (hW : Wl ≤ W) (hg : γ ≤ g1)
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (E : (1 - α ^ 2) * T + W = 2 * α * γ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hc : 0 ≤ Tl * (1 - w * w) + Wl - 2 * w * g1) : w ≤ α := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : Tl * (1 - w * w) ≤ T * (1 - w * w) := mul_le_mul_of_nonneg_right hTl (by nlinarith)
  have h2 : 2 * w * γ ≤ 2 * w * g1 := by nlinarith
  have key : (1 - α ^ 2) * T + W - 2 * α * γ - (T * (1 - w * w) + W - 2 * w * γ)
      = (w - α) * (T * (w + α) + 2 * γ) := by ring
  have hpos : 0 < (w - α) * (T * (w + α) + 2 * γ) := by
    apply mul_pos (by linarith)
    have : 0 < T * (w + α) := mul_pos hT (by linarith)
    linarith
  linarith

/-- A certified upper bound for the root of `(1 - a²) T + W = 2aγ`. -/
lemma alpha_hi {T W γ α w Th Wh g0 : ℝ} (hT : 0 < T) (hTh : T ≤ Th) (hW : W ≤ Wh) (hg : g0 ≤ γ)
    (hγ : 0 ≤ γ) (E : (1 - α ^ 2) * T + W = 2 * α * γ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hc : Th * (1 - w * w) + Wh - 2 * w * g0 ≤ 0) : α ≤ w := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : T * (1 - w * w) ≤ Th * (1 - w * w) := mul_le_mul_of_nonneg_right hTh (by nlinarith)
  have h2 : 2 * w * g0 ≤ 2 * w * γ := by nlinarith
  have key : (T * (1 - w * w) + W - 2 * w * γ) - ((1 - α ^ 2) * T + W - 2 * α * γ)
      = (α - w) * (T * (α + w) + 2 * γ) := by ring
  have hpos : 0 < (α - w) * (T * (α + w) + 2 * γ) := by
    apply mul_pos (by linarith)
    have : 0 < T * (α + w) := mul_pos hT (by linarith)
    linarith
  linarith

lemma csR_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) : csR s n ≤ csR t n := by
  have h4 := pow_le_pow_left₀ hs hst 4
  have h8 := pow_le_pow_left₀ hs hst 8
  have h12 := pow_le_pow_left₀ hs hst 12
  match n with
  | 0 => simp [csR]
  | 1 => simpa [csR] using h4
  | 2 => simp only [csR]; linarith
  | _ + 3 => simp only [csR]; linarith

end Real

/-! ### Casts from the checker -/

section Cast

lemma cast_Tq (q : ℚ) : ((Tq q : ℚ) : ℝ) = cot2 q := by
  simp [Tq, cot2, sq]

lemma cast_cos4q (q : ℚ) : ((cos4q q : ℚ) : ℝ) = cos4 q := by
  simp [cos4q, cos4, sq]

lemma cast_sin4lo (a c : ℚ) :
    ((sin4lo a c : ℚ) : ℝ) = 4 * (a : ℝ) * (1 - (c : ℝ) ^ 2) / (1 + (c : ℝ) ^ 2) ^ 2 := by
  simp [sin4lo, sq]

lemma cast_sin4hi (a c : ℚ) :
    ((sin4hi a c : ℚ) : ℝ) = min 1 (4 * (c : ℝ) * (1 - (a : ℝ) ^ 2) / (1 + (a : ℝ) ^ 2) ^ 2) := by
  simp [sin4hi, sq, Rat.cast_min]

lemma cast_mlo (a0 a1 b0 b1 : ℚ) : ((mlo a0 a1 b0 b1 : ℚ) : ℝ)
    = min (min ((a0 : ℝ) * b0) ((a0 : ℝ) * b1)) (min ((a1 : ℝ) * b0) ((a1 : ℝ) * b1)) := by
  simp [mlo, Rat.cast_min]

lemma cast_mhi (a0 a1 b0 b1 : ℚ) : ((mhi a0 a1 b0 b1 : ℚ) : ℝ)
    = max (max ((a0 : ℝ) * b0) ((a0 : ℝ) * b1)) (max ((a1 : ℝ) * b0) ((a1 : ℝ) * b1)) := by
  simp [mhi, Rat.cast_max]

lemma cast_absLo (l h : ℚ) : ((absLo l h : ℚ) : ℝ) = max (max (l : ℝ) (-(h : ℝ))) 0 := by
  simp [absLo, Rat.cast_max]

lemma cast_absHi (l h : ℚ) : ((absHi l h : ℚ) : ℝ) = max (h : ℝ) (-(l : ℝ)) := by
  simp [absHi, Rat.cast_max]

lemma cast_csq (q : ℚ) (n : ℕ) : ((csq q n : ℚ) : ℝ) = csR q n := by
  match n with
  | 0 => simp [csq, csR]
  | 1 => simp [csq, csR]; ring
  | 2 => simp [csq, csR]; ring
  | _ + 3 => simp [csq, csR]; ring

lemma candOf_sum (k : ℕ) : (candOf k).1 + (candOf k).2.1 + (candOf k).2.2 = 3 := by
  unfold candOf
  split <;> rfl

end Cast

/-! ### The enclosures of a box -/

section Encl

variable {b : Box} {w : Wit} {p : Pt}

/-- Sanity of the box, cast to `ℝ`. -/
structure Sane (b : Box) : Prop where
  x0 : (0 : ℝ) ≤ b.x0
  x01 : (b.x0 : ℝ) ≤ b.x1
  x1 : (b.x1 : ℝ) ≤ 1
  y0 : (0 : ℝ) ≤ b.y0
  y01 : (b.y0 : ℝ) ≤ b.y1
  y1 : (b.y1 : ℝ) ≤ 1
  g0 : (0 : ℝ) ≤ b.g0
  g01 : (b.g0 : ℝ) ≤ b.g1
  g1 : (b.g1 : ℝ) ≤ 1
  W0 : (0 : ℝ) ≤ b.W0
  xy : (0 : ℝ) < b.x1 + b.y1
  zlo : (b.zlo : ℝ) < 1

lemma sane_of_pre (h : b.pre = true) : Sane b := by
  simp only [Box.pre, Box.sane, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, _⟩, h12⟩, h13⟩ := h
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4,
    by exact_mod_cast h5, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8,
    by exact_mod_cast h9, by exact_mod_cast h10, by exact_mod_cast h12, by exact_mod_cast h13⟩

lemma zlo_eq : ((b.zlo : ℚ) : ℝ) = (1 - (b.x1 : ℝ) * b.y1) / (b.x1 + b.y1) := by
  simp [Box.zlo]

lemma zlo_le (hs : Sane b) (hm : b.Mem p) (hv : p.Valid) : (b.zlo : ℝ) ≤ p.z := by
  rw [zlo_eq, div_le_iff₀ hs.xy]
  obtain ⟨_, hx1, _, hy1, -⟩ := hm
  have hx := hv.x_pos; have hy := hv.y_pos; have hz := hv.z_pos
  have := hv.rel
  have hxy : p.x * p.y ≤ b.x1 * b.y1 := mul_le_mul hx1 hy1 hy.le (by linarith)
  nlinarith

lemma zlo_nonneg (hs : Sane b) : (0 : ℝ) ≤ b.zlo := by
  rw [zlo_eq]
  apply div_nonneg _ hs.xy.le
  have := mul_le_mul hs.x1 hs.y1 (by linarith [hs.y0, hs.y01]) zero_le_one
  linarith

lemma le_zhi (hs : Sane b) (hm : b.Mem p) (hv : p.Valid) (h : b.zhiOK = true) :
    p.z ≤ (b.zhi : ℝ) ∧ (b.zhi : ℝ) < 1 := by
  simp only [Box.zhiOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (0 : ℝ) < b.x0 + b.y0 := by exact_mod_cast h1
  have h2' : (1 : ℝ) - b.x0 * b.y0 < b.x0 + b.y0 := by exact_mod_cast h2
  have e : ((b.zhi : ℚ) : ℝ) = (1 - (b.x0 : ℝ) * b.y0) / (b.x0 + b.y0) := by simp [Box.zhi]
  rw [e]
  obtain ⟨hx0, _, hy0, _, -⟩ := hm
  have hz := hv.z_pos
  have := hv.rel
  have hxy : (b.x0 : ℝ) * b.y0 ≤ p.x * p.y := mul_le_mul hx0 hy0 hs.y0 (by linarith [hv.x_pos])
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ h1']; nlinarith
  · rw [div_lt_one h1']; exact h2'

/-- `W ≤ 2γ`, from `E1`. -/
lemma W_le_two (hv : p.Valid) : p.W ≤ 2 * p.γ := by
  have h1 := hv.E1
  have := cot2_pos hv.x_pos hv.x_lt
  have : 0 ≤ (1 - p.α ^ 2) * cot2 p.x := mul_nonneg (by nlinarith [hv.α_nonneg, hv.α_le]) this.le
  nlinarith [hv.α_le, hv.γ_nonneg]

lemma W_nonneg (hv : p.Valid) : 0 ≤ p.W := by
  rw [hv.hW]
  exact mul_nonneg (by nlinarith [hv.γ_nonneg, hv.γ_le]) (cot2_nonneg hv.z_pos.le hv.z_lt)

lemma Wlo_le (hs : Sane b) (hm : b.Mem p) (hv : p.Valid) : (b.Wlo : ℝ) ≤ p.W := by
  have e : ((b.Wlo : ℚ) : ℝ) = max (b.W0 : ℝ) (cot2 b.zlo * (1 - (b.g1 : ℝ) * b.g1)) := by
    simp [Box.Wlo, Rat.cast_max, cast_Tq]
  rw [e]
  obtain ⟨-, -, -, -, -, hg1, hW0, -⟩ := id hm
  refine max_le hW0 ?_
  rw [hv.hW]
  have hT := cot2_mono (zlo_nonneg hs) (zlo_le hs hm hv) hv.z_lt
  have hT0 := cot2_nonneg (zlo_nonneg hs) hs.zlo
  have hg : 0 ≤ 1 - (b.g1 : ℝ) * b.g1 := by nlinarith [hs.g1, hs.g0, hs.g01]
  have hγ : 1 - (b.g1 : ℝ) * b.g1 ≤ 1 - p.γ ^ 2 := by nlinarith [hv.γ_nonneg]
  calc cot2 b.zlo * (1 - (b.g1 : ℝ) * b.g1) ≤ cot2 p.z * (1 - (b.g1 : ℝ) * b.g1) :=
        mul_le_mul_of_nonneg_right hT hg
    _ ≤ cot2 p.z * (1 - p.γ ^ 2) := mul_le_mul_of_nonneg_left hγ (le_trans hT0 hT)
    _ = (1 - p.γ ^ 2) * cot2 p.z := by ring

lemma le_Whi (hs : Sane b) (hm : b.Mem p) (hv : p.Valid) : p.W ≤ (b.Whi : ℝ) := by
  obtain ⟨-, -, -, -, hg0, hg1, -, hW1⟩ := id hm
  have h2 : p.W ≤ 2 * (b.g1 : ℝ) := by linarith [W_le_two hv]
  unfold Box.Whi
  split_ifs with h
  · obtain ⟨hz, hz1⟩ := le_zhi hs hm hv h
    have e : (((min (min b.W1 (2 * b.g1)) (Tq b.zhi * (1 - b.g0 * b.g0)) : ℚ)) : ℝ)
        = min (min (b.W1 : ℝ) (2 * b.g1)) (cot2 b.zhi * (1 - (b.g0 : ℝ) * b.g0)) := by
      simp [Rat.cast_min, cast_Tq]
    rw [e]
    refine le_min (le_min hW1 h2) ?_
    rw [hv.hW]
    have hT := cot2_mono hv.z_pos.le hz hz1
    have hT0 := cot2_nonneg hv.z_pos.le hv.z_lt
    have hγ : 1 - p.γ ^ 2 ≤ 1 - (b.g0 : ℝ) * b.g0 := by nlinarith [hs.g0]
    have hγ0 : 0 ≤ 1 - p.γ ^ 2 := by nlinarith [hv.γ_nonneg, hv.γ_le]
    calc (1 - p.γ ^ 2) * cot2 p.z ≤ (1 - (b.g0 : ℝ) * b.g0) * cot2 p.z :=
          mul_le_mul_of_nonneg_right hγ hT0
      _ ≤ (1 - (b.g0 : ℝ) * b.g0) * cot2 b.zhi :=
          mul_le_mul_of_nonneg_left hT (le_trans hγ0 hγ)
      _ = cot2 b.zhi * (1 - (b.g0 : ℝ) * b.g0) := by ring
  · have e : (((min b.W1 (2 * b.g1)) : ℚ) : ℝ) = min (b.W1 : ℝ) (2 * b.g1) := by
      simp [Rat.cast_min]
    rw [e]
    exact le_min hW1 h2

lemma Wlo_nonneg (hs : Sane b) : (0 : ℝ) ≤ b.Wlo := by
  have e : ((b.Wlo : ℚ) : ℝ) = max (b.W0 : ℝ) (cot2 b.zlo * (1 - (b.g1 : ℝ) * b.g1)) := by
    simp [Box.Wlo, Rat.cast_max, cast_Tq]
  rw [e]; exact le_trans hs.W0 (le_max_left _ _)

/-- The lower witness for a root. -/
lemma root_lo {t0 g1 wv : ℚ} {T Wv γ a t : ℝ} (h : loOK t0 (b.Wlo) g1 wv = true)
    (ht0 : (0 : ℝ) ≤ t0) (ht : (t0 : ℝ) ≤ t) (htp : 0 < t) (ht1 : t < 1) (hT : T = cot2 t)
    (hW : (b.Wlo : ℝ) ≤ Wv)
    (hg : γ ≤ g1) (hγ : 0 ≤ γ) (ha : 0 ≤ a) (E : (1 - a ^ 2) * T + Wv = 2 * a * γ) :
    (wv : ℝ) ≤ a ∧ (0 : ℝ) ≤ wv := by
  simp only [loOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h0, h1⟩, h2⟩
  · subst h; simp [ha]
  · have h2' : (0 : ℝ) ≤ cot2 t0 * (1 - (wv : ℝ) * wv) + b.Wlo - 2 * wv * g1 := by
      have : ((0 : ℚ) : ℝ) ≤ ((Tq t0 * (1 - wv * wv) + b.Wlo - 2 * wv * g1 : ℚ) : ℝ) := by exact_mod_cast h2
      simpa [cast_Tq] using this
    have h0' : (0 : ℝ) ≤ wv := by exact_mod_cast h0
    have h1' : (wv : ℝ) ≤ 1 := by exact_mod_cast h1
    have hTp : 0 < T := by rw [hT]; exact cot2_pos htp ht1
    exact ⟨alpha_lo hTp (by rw [hT]; exact cot2_mono ht0 ht ht1) hW hg hγ ha E h0' h1' h2', h0'⟩

/-- The upper witness for a root. -/
lemma root_hi {t1 g0 wv : ℚ} {T Wv γ a t : ℝ} (h : hiOK t1 (b.Whi) g0 wv = true)
    (ht0 : 0 < t) (ht : t ≤ (t1 : ℝ)) (hT : T = cot2 t) (hW : Wv ≤ (b.Whi : ℝ))
    (hg : (g0 : ℝ) ≤ γ) (hγ : 0 ≤ γ) (ha1 : a ≤ 1) (E : (1 - a ^ 2) * T + Wv = 2 * a * γ) :
    a ≤ (wv : ℝ) := by
  simp only [hiOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨h1, h0⟩, hw1⟩, h2⟩
  · subst h; simpa using ha1
  · have h1' : (t1 : ℝ) < 1 := by exact_mod_cast h1
    have h2' : cot2 t1 * (1 - (wv : ℝ) * wv) + b.Whi - 2 * wv * g0 ≤ 0 := by
      have : ((Tq t1 * (1 - wv * wv) + b.Whi - 2 * wv * g0 : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) := by exact_mod_cast h2
      simpa [cast_Tq] using this
    have h0' : (0 : ℝ) ≤ wv := by exact_mod_cast h0
    have hw1' : (wv : ℝ) ≤ 1 := by exact_mod_cast hw1
    have ht1 : t < 1 := lt_of_le_of_lt ht h1'
    have hTp : 0 < T := by rw [hT]; exact cot2_pos ht0 ht1
    exact alpha_hi hTp (by rw [hT]; exact cot2_mono ht0.le ht h1') hW hg hγ E h0' hw1' h2'

/-- All enclosures of a box with certified witnesses. -/
structure Encl (b : Box) (w : Wit) (p : Pt) : Prop where
  sane : Sane b
  Wlo : (b.Wlo : ℝ) ≤ p.W
  Whi : p.W ≤ b.Whi
  aLo : (w.aLo : ℝ) ≤ p.α
  aLo0 : (0 : ℝ) ≤ w.aLo
  aHi : p.α ≤ w.aHi
  bLo : (w.bLo : ℝ) ≤ p.β
  bLo0 : (0 : ℝ) ≤ w.bLo
  bHi : p.β ≤ w.bHi
  rlo : (w.rlo b : ℝ) ≤ p.ρ
  rlo0 : (0 : ℝ) ≤ w.rlo b
  rhi : p.ρ ≤ w.rhi b

lemma alpha_pos (hv : p.Valid) : 0 < p.α := by
  rcases hv.α_nonneg.eq_or_lt with h | h
  · have := hv.E1; rw [← h] at this
    have := cot2_pos hv.x_pos hv.x_lt; have := W_nonneg hv
    nlinarith
  · exact h

lemma beta_pos (hv : p.Valid) : 0 < p.β := by
  rcases hv.β_nonneg.eq_or_lt with h | h
  · have := hv.E2; rw [← h] at this
    have := cot2_pos hv.y_pos hv.y_lt; have := W_nonneg hv
    nlinarith
  · exact h

lemma rho_eq (hv : p.Valid) : p.ρ = p.γ - p.W / (p.α + p.β) := by
  have h := add_pos (alpha_pos hv) (beta_pos hv)
  rw [hv.E3]; field_simp; ring

lemma encl (hpre : b.pre = true) (hok : w.ok b = true) (hm : b.Mem p) (hv : p.Valid) : Encl b w p := by
  have hs := sane_of_pre hpre
  have hWlo := Wlo_le hs hm hv
  have hWhi := le_Whi hs hm hv
  obtain ⟨hx0, hx1, hy0, hy1, hg0, hg1, -, -⟩ := id hm
  simp only [Wit.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨ha, ha'⟩, hb⟩, hb'⟩ := hok
  obtain ⟨haLo, haLo0⟩ := root_lo ha hs.x0 hx0 hv.x_pos hv.x_lt rfl hWlo hg1 hv.γ_nonneg hv.α_nonneg hv.E1
  obtain ⟨hbLo, hbLo0⟩ := root_lo hb hs.y0 hy0 hv.y_pos hv.y_lt rfl hWlo hg1 hv.γ_nonneg hv.β_nonneg hv.E2
  have haHi := root_hi ha' hv.x_pos hx1 rfl hWhi hg0 hv.γ_nonneg hv.α_le hv.E1
  have hbHi := root_hi hb' hv.y_pos hy1 rfl hWhi hg0 hv.γ_nonneg hv.β_le hv.E2
  have hα := alpha_pos hv
  have hβ := beta_pos hv
  have hab : 0 < p.α + p.β := add_pos hα hβ
  have hρ := rho_eq hv
  have hW0 := W_nonneg hv
  have hWl0 := Wlo_nonneg hs
  refine ⟨hs, hWlo, hWhi, haLo, haLo0, haHi, hbLo, hbLo0, hbHi, ?_, ?_, ?_⟩
  · unfold Wit.rlo
    split_ifs with h
    · have e : ((max 0 (b.g0 - b.Whi / (w.aLo + w.bLo)) : ℚ) : ℝ)
          = max 0 ((b.g0 : ℝ) - b.Whi / (w.aLo + w.bLo)) := by simp [Rat.cast_max]
      rw [e]
      refine max_le hv.ρ_nonneg ?_
      have h' : (0 : ℝ) < w.aLo + w.bLo := by exact_mod_cast h
      have : p.W / (p.α + p.β) ≤ (b.Whi : ℝ) / (w.aLo + w.bLo) := by
        rw [div_le_div_iff₀ hab h']
        have := mul_le_mul hWhi (by linarith : (w.aLo : ℝ) + w.bLo ≤ p.α + p.β) h'.le (by linarith)
        nlinarith
      rw [hρ]; linarith
    · simpa using hv.ρ_nonneg
  · unfold Wit.rlo
    split_ifs with h
    · have e : ((max 0 (b.g0 - b.Whi / (w.aLo + w.bLo)) : ℚ) : ℝ)
          = max 0 ((b.g0 : ℝ) - b.Whi / (w.aLo + w.bLo)) := by simp [Rat.cast_max]
      rw [e]; exact le_max_left _ _
    · simp
  · unfold Wit.rhi
    split_ifs with h
    · have e : ((min 1 (b.g1 - b.Wlo / (w.aHi + w.bHi)) : ℚ) : ℝ)
          = min 1 ((b.g1 : ℝ) - b.Wlo / (w.aHi + w.bHi)) := by simp [Rat.cast_min]
      rw [e]
      refine le_min hv.ρ_le ?_
      have h' : (0 : ℝ) < w.aHi + w.bHi := by exact_mod_cast h
      have : (b.Wlo : ℝ) / (w.aHi + w.bHi) ≤ p.W / (p.α + p.β) := by
        rw [div_le_div_iff₀ h' hab]
        have := mul_le_mul hWlo (by linarith : p.α + p.β ≤ (w.aHi : ℝ) + w.bHi) hab.le hW0
        nlinarith
      rw [hρ]; linarith
    · simpa using hv.ρ_le

end Encl

/-! ### Soundness of the leaf checks -/

section Leaf

variable {b : Box} {w : Wit} {p : Pt}

lemma tag0_sound (h : decide ((1 + b.x1) * (1 + b.y1) ≤ 2) = true) (hm : b.Mem p) (hv : p.Valid) :
    False := by
  rw [decide_eq_true_eq] at h
  have h' : (1 + (b.x1 : ℝ)) * (1 + b.y1) ≤ 2 := by exact_mod_cast h
  obtain ⟨-, hx1, -, hy1, -⟩ := hm
  have hx := hv.x_pos; have hy := hv.y_pos; have hz := hv.z_lt; have := hv.rel
  have : (1 + p.x) * (1 + p.y) ≤ (1 + b.x1) * (1 + b.y1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

lemma area_sound (he : Encl b w p) (hv : p.Valid) (hm : b.Mem p) (k : ℕ)
    (h : decide (w.areaHi b < b.Glo k) = true) : p.Goal := by
  rw [decide_eq_true_eq] at h
  have h' : ((w.areaHi b : ℚ) : ℝ) < ((b.Glo k : ℚ) : ℝ) := by exact_mod_cast h
  have e1 : ((w.areaHi b : ℚ) : ℝ) = ((w.aHi : ℝ)) ^ 4 + (w.bHi : ℝ) ^ 4 + (b.g1 : ℝ) ^ 4
      + (w.rhi b : ℝ) ^ 4 := by simp [Wit.areaHi]; ring
  have e2 : ((b.Glo k : ℚ) : ℝ) = 1 + csR b.x0 (candOf k).1 + csR b.y0 (candOf k).2.1
      + csR b.zlo (candOf k).2.2 := by simp [Box.Glo, cast_csq]
  rw [e1, e2] at h'
  obtain ⟨hx0, -, hy0, -, -, hg1, -⟩ := id hm
  have hs := he.sane
  have g1 := csR_mono hs.x0 hx0 (candOf k).1
  have g2 := csR_mono hs.y0 hy0 (candOf k).2.1
  have g3 := csR_mono (zlo_nonneg hs) (zlo_le hs hm hv) (candOf k).2.2
  have hG := hv.G_ge _ _ _ (candOf_sum k)
  have a1 := pow_le_pow_left₀ hv.α_nonneg he.aHi 4
  have a2 := pow_le_pow_left₀ hv.β_nonneg he.bHi 4
  have a3 := pow_le_pow_left₀ hv.γ_nonneg hg1 4
  have a4 := pow_le_pow_left₀ hv.ρ_nonneg he.rhi 4
  unfold Pt.Goal
  linarith

lemma rho_sound (he : Encl b w p) (hv : p.Valid) (h : decide (w.rhi b < 0) = true) : False := by
  rw [decide_eq_true_eq] at h
  have h' : ((w.rhi b : ℚ) : ℝ) < 0 := by exact_mod_cast h
  linarith [he.rhi, hv.ρ_nonneg]

lemma ab_sound (he : Encl b w p) (hv : p.Valid)
    (h : decide (w.rhi b * (w.aHi + w.bHi) < w.aLo * w.bLo) = true) : False := by
  rw [decide_eq_true_eq] at h
  have h' : ((w.rhi b : ℝ)) * (w.aHi + w.bHi) < (w.aLo : ℝ) * w.bLo := by exact_mod_cast h
  have hα := alpha_pos hv; have hβ := beta_pos hv
  have h1 : p.ρ * (p.α + p.β) ≤ (w.rhi b : ℝ) * (w.aHi + w.bHi) :=
    mul_le_mul he.rhi (by linarith [he.aHi, he.bHi]) (by linarith) (le_trans hv.ρ_nonneg he.rhi)
  have h2 : (w.aLo : ℝ) * w.bLo ≤ p.α * p.β := mul_le_mul he.aLo he.bLo he.bLo0 hα.le
  linarith [hv.NO]

/-- The quantities `s`, `u`, `v` of `E4`. -/
noncomputable def Pt.s (p : Pt) : ℝ := (p.α - p.β) * (p.γ - p.ρ)
noncomputable def Pt.u (p : Pt) : ℝ := 1 - p.γ ^ 2 - (1 - p.ρ ^ 2) * cos4 p.x - p.s * sin4 p.x
noncomputable def Pt.v (p : Pt) : ℝ := -p.W - (1 - p.ρ ^ 2) * sin4 p.x + p.s * cos4 p.x

lemma E4' (hv : p.Valid) : p.u ^ 2 + p.v ^ 2 = (p.γ ^ 2 + p.ρ ^ 2) ^ 2 := hv.E4

lemma s_encl (he : Encl b w p) (hm : b.Mem p) : (w.sLo b : ℝ) ≤ p.s ∧ p.s ≤ (w.sHi b : ℝ) := by
  obtain ⟨-, -, -, -, hg0, hg1, -⟩ := id hm
  have e1 : ((w.sLo b : ℚ) : ℝ) = min (min (((w.aLo : ℝ) - w.bHi) * (b.g0 - w.rhi b))
      (((w.aLo : ℝ) - w.bHi) * (b.g1 - w.rlo b))) (min (((w.aHi : ℝ) - w.bLo) * (b.g0 - w.rhi b))
      (((w.aHi : ℝ) - w.bLo) * (b.g1 - w.rlo b))) := by simp [Wit.sLo, cast_mlo]
  have e2 : ((w.sHi b : ℚ) : ℝ) = max (max (((w.aLo : ℝ) - w.bHi) * (b.g0 - w.rhi b))
      (((w.aLo : ℝ) - w.bHi) * (b.g1 - w.rlo b))) (max (((w.aHi : ℝ) - w.bLo) * (b.g0 - w.rhi b))
      (((w.aHi : ℝ) - w.bLo) * (b.g1 - w.rlo b))) := by simp [Wit.sHi, cast_mhi]
  rw [e1, e2]
  exact mul_encl (by linarith [he.aLo, he.bHi]) (by linarith [he.aHi, he.bLo])
    (by linarith [he.rhi]) (by linarith [he.rlo])

lemma or_encl (he : Encl b w p) (hv : p.Valid) :
    (w.orLo b : ℝ) ≤ 1 - p.ρ ^ 2 ∧ 1 - p.ρ ^ 2 ≤ (w.orHi b : ℝ) := by
  have e1 : ((w.orLo b : ℚ) : ℝ) = 1 - (w.rhi b : ℝ) * w.rhi b := by simp [Wit.orLo]
  have e2 : ((w.orHi b : ℚ) : ℝ) = 1 - (w.rlo b : ℝ) * w.rlo b := by simp [Wit.orHi]
  rw [e1, e2]
  have := hv.ρ_nonneg; have := he.rhi; have := he.rlo; have := he.rlo0
  constructor <;> nlinarith

lemma cos4_encl (he : Encl b w p) (hm : b.Mem p) :
    (cos4q b.x1 : ℝ) ≤ cos4 p.x ∧ cos4 p.x ≤ (cos4q b.x0 : ℝ) := by
  obtain ⟨hx0, hx1, -⟩ := id hm
  rw [cast_cos4q, cast_cos4q]
  exact ⟨cos4_anti (le_trans he.sane.x0 hx0) hx1 he.sane.x1, cos4_anti he.sane.x0 hx0 (le_trans hx1 he.sane.x1)⟩

lemma sin4_encl (he : Encl b w p) (hm : b.Mem p) :
    (sin4lo b.x0 b.x1 : ℝ) ≤ sin4 p.x ∧ sin4 p.x ≤ (sin4hi b.x0 b.x1 : ℝ) := by
  obtain ⟨hx0, hx1, -⟩ := id hm
  rw [cast_sin4lo, cast_sin4hi]
  exact sin4_bounds he.sane.x0 hx0 hx1 he.sane.x1

lemma uv_encl (he : Encl b w p) (hm : b.Mem p) (hv : p.Valid) :
    (w.uLo b : ℝ) ≤ p.u ∧ p.u ≤ (w.uHi b : ℝ) ∧ (w.vLo b : ℝ) ≤ p.v ∧ p.v ≤ (w.vHi b : ℝ) := by
  obtain ⟨-, -, -, -, hg0, hg1, -⟩ := id hm
  obtain ⟨hs0, hs1⟩ := s_encl he hm
  obtain ⟨ho0, ho1⟩ := or_encl he hv
  obtain ⟨hc0, hc1⟩ := cos4_encl he hm
  obtain ⟨hn0, hn1⟩ := sin4_encl he hm
  obtain ⟨P0, P1⟩ := mul_encl ho0 ho1 hc0 hc1
  obtain ⟨Q0, Q1⟩ := mul_encl hs0 hs1 hn0 hn1
  obtain ⟨P0', P1'⟩ := mul_encl ho0 ho1 hn0 hn1
  obtain ⟨Q0', Q1'⟩ := mul_encl hs0 hs1 hc0 hc1
  have hγ0 := hv.γ_nonneg
  have hg0' := he.sane.g0
  have e1 : ((w.uLo b : ℚ) : ℝ) = (1 - (b.g1 : ℝ) * b.g1)
      - ((mhi (w.orLo b) (w.orHi b) (cos4q b.x1) (cos4q b.x0) : ℚ) : ℝ)
      - ((mhi (w.sLo b) (w.sHi b) (sin4lo b.x0 b.x1) (sin4hi b.x0 b.x1) : ℚ) : ℝ) := by
    simp [Wit.uLo]
  have e2 : ((w.uHi b : ℚ) : ℝ) = (1 - (b.g0 : ℝ) * b.g0)
      - ((mlo (w.orLo b) (w.orHi b) (cos4q b.x1) (cos4q b.x0) : ℚ) : ℝ)
      - ((mlo (w.sLo b) (w.sHi b) (sin4lo b.x0 b.x1) (sin4hi b.x0 b.x1) : ℚ) : ℝ) := by
    simp [Wit.uHi]
  have e3 : ((w.vLo b : ℚ) : ℝ) = -(b.Whi : ℝ)
      - ((mhi (w.orLo b) (w.orHi b) (sin4lo b.x0 b.x1) (sin4hi b.x0 b.x1) : ℚ) : ℝ)
      + ((mlo (w.sLo b) (w.sHi b) (cos4q b.x1) (cos4q b.x0) : ℚ) : ℝ) := by
    simp [Wit.vLo]
  have e4 : ((w.vHi b : ℚ) : ℝ) = -(b.Wlo : ℝ)
      - ((mlo (w.orLo b) (w.orHi b) (sin4lo b.x0 b.x1) (sin4hi b.x0 b.x1) : ℚ) : ℝ)
      + ((mhi (w.sLo b) (w.sHi b) (cos4q b.x1) (cos4q b.x0) : ℚ) : ℝ) := by
    simp [Wit.vHi]
  rw [e1, e2, e3, e4, cast_mhi, cast_mhi, cast_mlo, cast_mlo, cast_mhi, cast_mlo, cast_mlo, cast_mhi]
  unfold Pt.u Pt.v
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · linarith [he.Whi]
  · linarith [he.Wlo]

lemma Fpos_sound (he : Encl b w p) (hm : b.Mem p) (hv : p.Valid)
    (h : decide ((b.g1 * b.g1 + w.rhi b * w.rhi b) * (b.g1 * b.g1 + w.rhi b * w.rhi b) <
      absLo (w.uLo b) (w.uHi b) * absLo (w.uLo b) (w.uHi b) +
        absLo (w.vLo b) (w.vHi b) * absLo (w.vLo b) (w.vHi b)) = true) : False := by
  rw [decide_eq_true_eq] at h
  have h' : ((b.g1 : ℝ) * b.g1 + (w.rhi b : ℝ) * w.rhi b) * ((b.g1 : ℝ) * b.g1 + (w.rhi b : ℝ) * w.rhi b) <
      (absLo (w.uLo b) (w.uHi b) : ℝ) * (absLo (w.uLo b) (w.uHi b) : ℝ) +
        (absLo (w.vLo b) (w.vHi b) : ℝ) * (absLo (w.vLo b) (w.vHi b) : ℝ) := by exact_mod_cast h
  rw [cast_absLo, cast_absLo] at h'
  obtain ⟨hu0, hu1, hv0, hv1⟩ := uv_encl he hm hv
  have a1 := absLo_sq hu0 hu1
  have a2 := absLo_sq hv0 hv1
  have hE := E4' hv
  obtain ⟨-, -, -, -, -, hg1, -⟩ := id hm
  have hq : p.γ ^ 2 + p.ρ ^ 2 ≤ (b.g1 : ℝ) * b.g1 + (w.rhi b : ℝ) * w.rhi b := by
    have := hv.γ_nonneg; have := hv.ρ_nonneg; have := he.rhi
    nlinarith
  have hq0 : 0 ≤ p.γ ^ 2 + p.ρ ^ 2 := by positivity
  have := mul_le_mul hq hq hq0 (le_trans hq0 hq)
  nlinarith

lemma Fneg_sound (he : Encl b w p) (hm : b.Mem p) (hv : p.Valid)
    (h : decide (absHi (w.uLo b) (w.uHi b) * absHi (w.uLo b) (w.uHi b) +
      absHi (w.vLo b) (w.vHi b) * absHi (w.vLo b) (w.vHi b) <
      (b.g0 * b.g0 + w.rlo b * w.rlo b) * (b.g0 * b.g0 + w.rlo b * w.rlo b)) = true) : False := by
  rw [decide_eq_true_eq] at h
  have h' : (absHi (w.uLo b) (w.uHi b) : ℝ) * (absHi (w.uLo b) (w.uHi b) : ℝ) +
        (absHi (w.vLo b) (w.vHi b) : ℝ) * (absHi (w.vLo b) (w.vHi b) : ℝ) <
      ((b.g0 : ℝ) * b.g0 + (w.rlo b : ℝ) * w.rlo b) * ((b.g0 : ℝ) * b.g0 + (w.rlo b : ℝ) * w.rlo b) := by
    exact_mod_cast h
  rw [cast_absHi, cast_absHi] at h'
  obtain ⟨hu0, hu1, hv0, hv1⟩ := uv_encl he hm hv
  have a1 := sq_le_absHi hu0 hu1
  have a2 := sq_le_absHi hv0 hv1
  have hE := E4' hv
  obtain ⟨-, -, -, -, hg0, -⟩ := id hm
  have hq : (b.g0 : ℝ) * b.g0 + (w.rlo b : ℝ) * w.rlo b ≤ p.γ ^ 2 + p.ρ ^ 2 := by
    have := he.sane.g0; have := he.rlo0; have := he.rlo
    nlinarith
  have hq0 : 0 ≤ (b.g0 : ℝ) * b.g0 + (w.rlo b : ℝ) * w.rlo b := by
    nlinarith [mul_self_nonneg (b.g0 : ℝ), mul_self_nonneg (w.rlo b : ℝ)]
  have := mul_le_mul hq hq hq0 (le_trans hq0 hq)
  nlinarith

/-- **Soundness of a leaf check.** -/
theorem checkLeaf_sound {tag k : ℕ} (h : checkLeaf b tag k w = true) (hm : b.Mem p) (hv : p.Valid) :
    p.Goal := by
  unfold checkLeaf at h
  match tag, h with
  | 0, h => exact (tag0_sound h hm hv).elim
  | 1, h =>
    simp only [Bool.and_eq_true] at h
    have hs := sane_of_pre h.1
    have h2 := h.2; rw [decide_eq_true_eq] at h2
    have h2' : ((b.Whi : ℚ) : ℝ) < b.Wlo := by exact_mod_cast h2
    exact absurd (lt_of_le_of_lt (le_trans (Wlo_le hs hm hv) (le_Whi hs hm hv)) h2') (lt_irrefl _)
  | 2, h =>
    simp only [Bool.and_eq_true] at h
    exact (rho_sound (encl h.1.1 h.1.2 hm hv) hv h.2).elim
  | 3, h =>
    simp only [Bool.and_eq_true] at h
    exact area_sound (encl h.1.1 h.1.2 hm hv) hv hm k h.2
  | 4, h =>
    simp only [Bool.and_eq_true] at h
    exact (ab_sound (encl h.1.1 h.1.2 hm hv) hv h.2).elim
  | 5, h =>
    simp only [Bool.and_eq_true] at h
    exact (Fpos_sound (encl h.1.1 h.1.2 hm hv) hm hv h.2).elim
  | _ + 6, h =>
    simp only [Bool.and_eq_true] at h
    exact (Fneg_sound (encl h.1.1 h.1.2 hm hv) hm hv h.2).elim

end Leaf

/-! ### Soundness of the tree runner -/

section Run

lemma cast_mid (a c : ℚ) : (((a + c) / 2 : ℚ) : ℝ) = ((a : ℝ) + c) / 2 := by push_cast; ring

/-- Every point of a box lies in one of its halves. -/
lemma half_mem {b : Box} {p : Pt} (d : ℕ) (hm : b.Mem p) :
    (b.half d false).Mem p ∨ (b.half d true).Mem p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  match d with
  | 0 =>
    rcases le_total p.x (((b.x0 + b.x1) / 2 : ℚ) : ℝ) with h | h
    · left; exact ⟨h1, h, h3, h4, h5, h6, h7, h8⟩
    · right; exact ⟨h, h2, h3, h4, h5, h6, h7, h8⟩
  | 1 =>
    rcases le_total p.y (((b.y0 + b.y1) / 2 : ℚ) : ℝ) with h | h
    · left; exact ⟨h1, h2, h3, h, h5, h6, h7, h8⟩
    · right; exact ⟨h1, h2, h, h4, h5, h6, h7, h8⟩
  | 2 =>
    rcases le_total p.γ (((b.g0 + b.g1) / 2 : ℚ) : ℝ) with h | h
    · left; exact ⟨h1, h2, h3, h4, h5, h, h7, h8⟩
    · right; exact ⟨h1, h2, h3, h4, h, h6, h7, h8⟩
  | _ + 3 =>
    rcases le_total p.W (((b.W0 + b.W1) / 2 : ℚ) : ℝ) with h | h
    · left; exact ⟨h1, h2, h3, h4, h5, h6, h7, h⟩
    · right; exact ⟨h1, h2, h3, h4, h5, h6, h, h8⟩

/-- **Soundness of the runner**: if a certificate is accepted on a box, the core inequality holds at every
valid point of the box. -/
theorem run_sound (ext : Box → Bool) (hext : ∀ b, ext b = true → ∀ p, b.Mem p → p.Valid → p.Goal) :
    ∀ (n : ℕ) (b : Box) (l l' : List ℕ), run ext n b l = some l' →
      ∀ p, b.Mem p → p.Valid → p.Goal := by
  intro n
  induction n with
  | zero => intro b l l' h; simp [run] at h
  | succ n ih =>
    intro b l l' h p hm hv
    match l, h with
    | [], h => simp [run] at h
    | t :: ts, h =>
      simp only [run] at h
      split_ifs at h with h4 h11 hext'
      · split at h
        · rename_i ts' h1
          rcases half_mem t hm with hm' | hm'
          · exact ih _ _ _ h1 p hm' hv
          · exact ih _ _ _ h p hm' hv
        · simp at h
      · exact hext b hext' p hm hv
      · exact checkLeaf_sound (by assumption) hm hv

/-- **Soundness of a closed certificate.** -/
theorem sound_closes (ext : Box → Bool) (hext : ∀ b, ext b = true → ∀ p, b.Mem p → p.Valid → p.Goal)
    (b : Box) (l : List ℕ) (h : closes ext b l = true) : ∀ p, b.Mem p → p.Valid → p.Goal := by
  unfold closes at h
  split at h
  · rename_i h'
    exact run_sound ext hext 60 b l [] h'
  · simp at h

/-- Points of the configuration space lie in the root box. -/
lemma mem_rootBox {p : Pt} (hv : p.Valid) : rootBox.Mem p := by
  refine ⟨by simp [rootBox]; exact hv.x_pos.le, by simp [rootBox]; exact hv.x_lt.le,
    by simp [rootBox]; exact hv.y_pos.le, by simp [rootBox]; exact hv.y_lt.le,
    by simp [rootBox]; exact hv.γ_nonneg, by simp [rootBox]; exact hv.γ_le,
    by simp [rootBox]; exact W_nonneg hv, ?_⟩
  simp only [rootBox]
  have := W_le_two hv
  push_cast
  linarith [hv.γ_le]

end Run

end Malfatti.Apex
