import Modules.Rigidity.CornerRegion
import Mathlib.Analysis.Convex.Mul

/-!
# Two inequalities for the incircle branch of `n = 3`

When the incircle `I` belongs to an optimal packing of three discs, the other two discs `D`, `D'`
lie in corner regions (`Modules.Rigidity.CornerRegion`). Different corner regions are settled by
`incircle_two_cones`. In one corner region `c` (write `t = t_c`, `p = √r_D`, `q = √r_D'`) locking
leaves three shapes: a chain (`D`, `D'` both corner discs), a corner disc `D` with `D'` wedged
between `D`, `I` and a side (contact types 3.02 rigid and 3.04 flexible), and two wedged discs side
by side (3.05). This file proves the inequalities for the first two shapes.

* `wedged_sum_le`: corner disc `p ≤ t` and wedged disc `q ≤ t` with `q (1 - t²) ≤ t (1 - p)` give
  `p⁴ + q⁴ ≤ t⁴ + t⁸` or `p⁴ + q⁴ ≤ t⁴ + g⁴`, `g = t / (1 + t)`. The feasible set is a polygon in
  `(p, q)` and `x ↦ x⁴` is convex, so the maximum is at a vertex: `(t², t)` (the chain) or
  `(t, g)` (corner disc touching `I` plus the gap disc, radius `g² = t² / (1 + t)²`). This is the
  Andreatta–Bezdek–Boroński convexity in square-root coordinates.
* `wedged_of_noOverlap`: the polygon constraint follows from non-overlap of the two discs on the
  common side (`(a (1 - p²) - 2q)² ≥ 4 p² q²`, `a = 2t / (1 - t²)`) and `q ≤ t`.
* `gap_le`: the gap disc never beats greedy: `g⁴ ≤ t_c⁸` or `g⁴ ≤ t_{c'}⁴` for another corner
  `c'` (elimination of contact type 3.02).

The lemmas here are about real numbers. The geometric facts that produce their hypotheses from a
packing are proved in `Modules.Three.Side`: a disc touching side `k` and `I` (outside) has centre
`(1 - r) u_k ± 2 √r τ_k` (`sideDisc_cross_sq`); a corner disc of radius `ρ` touches side `k` at
tangential position `a (1 - ρ)` (`cross_cornerDisc_next`, `cross_cornerDisc_prev`); and non-overlap of
two discs on the same side bounds their tangential distance (`noOverlap_frame`, in
`area_le_of_corner_side`).
-/

namespace Malfatti

open Set

/-- Two-point convexity of `x ↦ x⁴` on `[0, ∞)`. -/
lemma pow_four_convex {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (l * x + (1 - l) * y) ^ 4 ≤ l * x ^ 4 + (1 - l) * y ^ 4 := by
  have h := (convexOn_pow (𝕜 := ℝ) 4).2 (mem_Ici.2 hx) (mem_Ici.2 hy) hl0 (by linarith : 0 ≤ 1 - l)
    (by ring)
  simpa [smul_eq_mul] using h

/-- **Corner disc plus wedged disc.** In square-root coordinates, if `0 ≤ p ≤ t`, `0 ≤ q ≤ t` and
`q (1 - t²) ≤ t (1 - p)`, then `p⁴ + q⁴` is at most the chain value `t⁴ + t⁸` or the corner-plus-gap
value `t⁴ + (t / (1 + t))⁴`. -/
lemma wedged_sum_le {t p q : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hp0 : 0 ≤ p) (hpt : p ≤ t)
    (hq0 : 0 ≤ q) (hqt : q ≤ t) (h : q * (1 - t ^ 2) ≤ t * (1 - p)) :
    p ^ 4 + q ^ 4 ≤ t ^ 4 + t ^ 8 ∨ p ^ 4 + q ^ 4 ≤ t ^ 4 + (t / (1 + t)) ^ 4 := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hg : t / (1 + t) = t * (1 - t) / (1 - t ^ 2) := by
    field_simp; ring
  have hg0 : 0 ≤ t / (1 + t) := by positivity
  -- easy corners of the polygon
  by_cases hp : p ≤ t ^ 2
  · left
    have : p ^ 4 ≤ (t ^ 2) ^ 4 := pow_le_pow_left₀ hp0 hp 4
    have : q ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ hq0 hqt 4
    nlinarith
  by_cases hq : q ≤ t / (1 + t)
  · right
    have : p ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ hp0 hpt 4
    have : q ^ 4 ≤ (t / (1 + t)) ^ 4 := pow_le_pow_left₀ hq0 hq 4
    linarith
  rw [not_le] at hp hq
  -- the slanted edge from `(t², t)` to `(t, g)`: `p = l t² + (1 - l) t`, `L(p) = l t + (1 - l) g`
  set l := (t - p) / (t - t ^ 2) with hl
  have htt : 0 < t - t ^ 2 := by nlinarith
  have hl0 : 0 ≤ l := div_nonneg (by linarith) htt.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one htt]; linarith
  have htt' := htt.ne'
  have h1t' : 1 - t ≠ 0 := by linarith
  have hpl : p = l * t ^ 2 + (1 - l) * t := by
    rw [hl]; field_simp; ring
  have hLp : l * t + (1 - l) * (t / (1 + t)) = t * (1 - p) / (1 - t ^ 2) := by
    have : (1 + t) ≠ 0 := by linarith
    have : 1 - t ≠ 0 := by linarith
    rw [hl]; field_simp; ring
  have hql : q ≤ l * t + (1 - l) * (t / (1 + t)) := by
    rw [hLp, le_div_iff₀ h1t]; exact h
  have cp := pow_four_convex (sq_nonneg t) ht0.le hl0 hl1
  have cq := pow_four_convex ht0.le hg0 hl0 hl1
  have hq4 : q ^ 4 ≤ (l * t + (1 - l) * (t / (1 + t))) ^ 4 := pow_le_pow_left₀ hq0 hql 4
  rw [← hpl] at cp
  -- `p⁴ + q⁴ ≤ l (t⁸ + t⁴) + (1 - l)(t⁴ + g⁴) ≤ max`
  have key : p ^ 4 + q ^ 4 ≤ l * (t ^ 4 + t ^ 8) + (1 - l) * (t ^ 4 + (t / (1 + t)) ^ 4) := by
    have : (t ^ 2) ^ 4 = t ^ 8 := by ring
    nlinarith
  rcases le_total (t ^ 8) ((t / (1 + t)) ^ 4) with hm | hm
  · right; nlinarith
  · left; nlinarith

/-- The wedge constraint from non-overlap. On the common side, the corner disc (radius `p²`) touches
at tangential position `a (1 - p²)` and the wedged disc (radius `q²`, touching `I`) at `2q`; they do
not overlap iff `(a (1 - p²) - 2q)² ≥ 4 p² q²`. With `q ≤ t` the wedged disc must be on the incircle
side, which gives `q (1 - t²) ≤ t (1 - p)`. -/
lemma wedged_of_noOverlap {t p q : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hp0 : 0 ≤ p) (hpt : p ≤ t)
    (_hq0 : 0 ≤ q) (hqt : q ≤ t)
    (h : 4 * p ^ 2 * q ^ 2 ≤ (2 * t / (1 - t ^ 2) * (1 - p ^ 2) - 2 * q) ^ 2) :
    q * (1 - t ^ 2) ≤ t * (1 - p) := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * t / (1 - t ^ 2) := ⟨_, rfl⟩
  rw [← ha] at h
  have hat : a * (1 - t ^ 2) = 2 * t := by rw [ha]; field_simp
  have e : (a * (1 - p ^ 2) - 2 * q) * (1 - t ^ 2) = 2 * t * (1 - p ^ 2) - 2 * q * (1 - t ^ 2) := by
    linear_combination (1 - p ^ 2) * hat
  -- `|a (1 - p²) - 2q| ≥ 2pq`
  have hcase : 2 * p * q ≤ a * (1 - p ^ 2) - 2 * q ∨ a * (1 - p ^ 2) - 2 * q ≤ -(2 * p * q) := by
    by_contra hc
    push Not at hc
    have h2 := sq_lt_sq' hc.2 hc.1
    have : (2 * p * q) ^ 2 = 4 * p ^ 2 * q ^ 2 := by ring
    linarith
  rcases hcase with hc | hc
  · -- `2q (1 + p) ≤ a (1 - p²)`: divide by `1 + p`
    have m := mul_le_mul_of_nonneg_right hc h1t.le
    have key : (q * (1 - t ^ 2) - t * (1 - p)) * (2 * (1 + p)) ≤ 0 := by nlinarith
    by_contra hlt
    rw [not_le] at hlt
    have := mul_pos (sub_pos.2 hlt) (by linarith : (0 : ℝ) < 2 * (1 + p))
    linarith
  · -- the wedged disc would be beyond the corner disc: `t (1 + p) ≤ q (1 - t²) ≤ t (1 - t²)`
    exfalso
    have m := mul_le_mul_of_nonneg_right hc h1t.le
    have key : (t * (1 + p) - q * (1 - t ^ 2)) * (2 * (1 - p)) ≤ 0 := by nlinarith
    have h1p : 0 < 2 * (1 - p) := by linarith
    have k2 : t * (1 + p) - q * (1 - t ^ 2) ≤ 0 := by
      by_contra hlt; rw [not_le] at hlt
      have := mul_pos hlt h1p; linarith
    have : q * (1 - t ^ 2) ≤ t * (1 - t ^ 2) := mul_le_mul_of_nonneg_right hqt h1t.le
    nlinarith [mul_pos ht0 (by nlinarith : (0 : ℝ) < p + t ^ 2)]

namespace Triangle

variable (T : Triangle)

/-- **The gap disc never beats greedy** (elimination of contact type 3.02). With `t = t_c` and
`g = t / (1 + t)` (the gap disc between the incircle and the first chain disc of corner `c` has radius
`g²`): either `g ≤ t²` (the second chain disc of `c` is at least as large) or `g ≤ t_{c+1}` or
`g ≤ t_{c+2}` (the first chain disc of another corner is). -/
lemma gap_le (c : Fin 3) :
    T.t c / (1 + T.t c) ≤ T.t c ^ 2 ∨ T.t c / (1 + T.t c) ≤ T.t (c + 1) ∨
      T.t c / (1 + T.t c) ≤ T.t (c + 2) := by
  have ht0 := T.pos c
  have hs := T.angle_sum_rotate c
  have h1 := T.pos (c + 1)
  have h2 := T.pos (c + 2)
  set t := T.t c
  set a := T.t (c + 1)
  set b := T.t (c + 2)
  have h1t : 0 < 1 + t := by linarith
  by_cases hbig : 1 ≤ t * (1 + t)
  · left; rw [div_le_iff₀ h1t]; nlinarith
  rw [not_le] at hbig
  by_contra hno
  push Not at hno
  obtain ⟨-, ha, hb⟩ := hno
  rw [lt_div_iff₀ h1t] at ha hb
  -- `1 = t a + a b + b t < 2 t g + g²` with `g = t/(1+t)`, and `t² (3 + 2t) ≤ (1 + t)²`
  have hab := mul_lt_mul'' ha hb (mul_pos h1 h1t).le (mul_pos h2 h1t).le
  have key : (1 + t) ^ 2 * (t * a + a * b + b * t) < t ^ 2 * (3 + 2 * t) := by
    nlinarith [mul_lt_mul_of_pos_left ha (mul_pos ht0 h1t), mul_lt_mul_of_pos_left hb (mul_pos ht0 h1t)]
  rw [hs] at key
  nlinarith [mul_pos ht0 (sub_pos.2 hbig)]

end Triangle

end Malfatti
