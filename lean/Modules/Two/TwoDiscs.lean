import Modules.Two.Separation
import Modules.Basic.Greedy
import Mathlib.Data.Finset.Max

/-!
# Two discs: the ingredients of Melissen's conjecture for `n = 2`

**Theorem** (`melissen_two`, in `Results.Two`). Two non-overlapping discs in a triangle have total area
at most that of the incircle plus the largest corner disc: `r₁² + r₂² ≤ 1 + max_k t_k⁴` (inradius `1`).
This file proves the steps below; `Results.Two` puts them together.

The proof goes through a *linear* statement, which is also sharp:

  `r₁ + r₂ ≤ 1 + max_k t_k²`                                   (`radius_sum_le`)

1. **Separation.** The discs are separated by the line perpendicular to `c₂ - c₁`; in squared form,
   `σ := r₁ + r₂ ≤ |c₂ - c₁|`. Put `q = d σ (c₂ - c₁) / |c₂ - c₁|²`, so `|q| ≤ d` and
   `⟪q, c₂ - c₁⟫ = d σ` (no square roots needed).
2. **Key lemma** (`Separation.add_dot_le_one`) for disc 2 with `q` and disc 1 with `-q`:
   `r₂ + ⟪q, c₂⟫ ≤ 1` and `r₁ - ⟪q, c₁⟫ ≤ 1`. Adding, `(1 + d) σ ≤ 2`.
   With `d = cos (2 φ_k) = (1 - t_k²) / (1 + t_k²)` for the largest `t_k` this is `σ ≤ 1 + t_k²`.
3. **Convexity.** `r₁² + r₂²` is convex, and on the polygon `0 ≤ rᵢ ≤ 1`, `r₁ + r₂ ≤ 1 + s` its
   maximum is at the vertices `(1, s)`, `(s, 1)`: so `r₁² + r₂² ≤ 1 + s²` (`sq_add_sq_le`).
4. `1 + t_k⁴` is the area of the chain packing with one disc in corner `k`, so it is `≤ greedyArea T 2`.

In the language of power diagrams: the separating line cuts `T` into two convex cells, and step 2 is the
LP-duality bound for the sum of the two cells' inradii, uniform in the direction of the cut. Andreatta,
Bezdek and Boroński prove `n = 2` by convexity of the area along the one-parameter family of rigid
arrangements; the argument here needs no such family.
-/

namespace Malfatti

open Triangle

namespace Separation

/-- **Two separated discs.** If `0 ≤ d ≤ cos (2 φ_k)` for all corners, then two non-overlapping discs in
the triangle satisfy `(1 + d) (r₁ + r₂) ≤ 2`. -/
theorem one_add_mul_radius_sum_le {T : Triangle} {D E : Disc} (hD : D.Inside T) (hE : E.Inside T)
    (hDE : D.NoOverlap E) (hr : 0 ≤ D.r) (hr' : 0 ≤ E.r) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ k, d ≤ cos2 (T.t k)) : (1 + d) * (D.r + E.r) ≤ 2 := by
  rcases (add_nonneg hr hr').eq_or_lt with h0 | hpos
  · rw [← h0]; norm_num
  set σ := D.r + E.r with hσ
  set ex := E.x - D.x
  set ey := E.y - D.y
  set N := ex ^ 2 + ey ^ 2 with hN_def
  have hN : σ ^ 2 ≤ N := by
    unfold Disc.NoOverlap at hDE
    have : N = (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2 := by simp only [hN_def, ex, ey]; ring
    rw [this]; exact hDE
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  set l := d * σ / N with hl
  have hlN : l * N = d * σ := by rw [hl]; field_simp
  -- `q = l (c₂ - c₁)` has `|q| ≤ d`
  have hqq : l ^ 2 * N ≤ d ^ 2 := by
    have e : l ^ 2 * N = (d * σ) ^ 2 / N := by rw [hl]; field_simp
    rw [e, div_le_iff₀ hNpos]
    nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 hN)]
  have h2 := add_dot_le_one hE hd0 hd (q := (l * ex, l * ey))
    (by simp only [dot]; nlinarith [hqq])
  have h1 := add_dot_le_one hD hd0 hd (q := (-(l * ex), -(l * ey)))
    (by simp only [dot]; nlinarith [hqq])
  simp only [dot, Disc.centre] at h1 h2
  have hsep : l * ex * E.x + l * ey * E.y + (-(l * ex) * D.x + -(l * ey) * D.y) = d * σ := by
    rw [← hlN, hN_def]; simp only [ex, ey]; ring
  nlinarith [hsep]

/-- `cos (2φ)` is antitone in `t = tan φ` on `[0, 1)`. -/
lemma cos2_le_cos2 {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : cos2 t ≤ cos2 s := by
  unfold cos2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul hst hst hs (hs.trans hst)]

lemma one_add_cos2_mul (t : ℝ) : (1 + cos2 t) * (1 + t ^ 2) = 2 := by
  unfold cos2
  have : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- **Sum of two radii.** Two non-overlapping discs in a triangle satisfy `r₁ + r₂ ≤ 1 + t_k²`, where
`t_k` is the largest of the three `t`'s (the smallest angle). Equality for the incircle and the corner
disc at `k`. -/
theorem radius_sum_le {T : Triangle} {D E : Disc} (hD : D.Inside T) (hE : E.Inside T)
    (hDE : D.NoOverlap E) (hr : 0 ≤ D.r) (hr' : 0 ≤ E.r) (k : Fin 3) (hk : ∀ j, T.t j ≤ T.t k) :
    D.r + E.r ≤ 1 + T.t k ^ 2 := by
  have hd0 : 0 ≤ cos2 (T.t k) := (cos2_pos (T.pos k) (T.lt_one k)).le
  have hd : ∀ j, cos2 (T.t k) ≤ cos2 (T.t j) := fun j => cos2_le_cos2 (T.pos j).le (hk j)
  have h := one_add_mul_radius_sum_le hD hE hDE hr hr' hd0 hd
  have e := one_add_cos2_mul (T.t k)
  have h1 : 0 < 1 + cos2 (T.t k) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 1 + T.t k ^ 2)]

/-- Convexity step: on `0 ≤ a, b ≤ 1`, `a + b ≤ 1 + s` the convex function `a² + b²` is at most its
value `1 + s²` at the vertices `(1, s)`, `(s, 1)`. -/
lemma sq_add_sq_le {a b s : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hs : 0 ≤ s)
    (hab : a + b ≤ 1 + s) : a ^ 2 + b ^ 2 ≤ 1 + s ^ 2 := by
  have h := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)
  rcases le_total (a + b) 1 with h1 | h1
  · nlinarith [mul_nonneg ha hb]
  · -- `a² + b² = (a + b)² - 2ab ≤ (a + b - 1)² + 1`, and `0 ≤ a + b - 1 ≤ s`
    have he0 : 0 ≤ a + b - 1 := by linarith
    have he : a + b - 1 ≤ s := by linarith
    nlinarith [mul_le_mul he he he0 hs]

end Separation

/-- The allocation of one corner disc to corner `k`. -/
def Allocation.single (k : Fin 3) : Allocation 1 :=
  ⟨fun i => if i = k then 1 else 0, by fin_cases k <;> simp [Fin.sum_univ_three]⟩

lemma chainArea_single (T : Triangle) (k : Fin 3) :
    chainArea T (Allocation.single k).count = 1 + T.t k ^ 4 := by
  rw [chainArea, Fin.sum_univ_three]
  fin_cases k
  · show 1 + ((∑ j : Fin 1, (T.t 0 ^ 4) ^ ((j : ℕ) + 1)) + (∑ j : Fin 0, (T.t 1 ^ 4) ^ ((j : ℕ) + 1))
      + ∑ j : Fin 0, (T.t 2 ^ 4) ^ ((j : ℕ) + 1)) = 1 + T.t 0 ^ 4
    simp
  · show 1 + ((∑ j : Fin 0, (T.t 0 ^ 4) ^ ((j : ℕ) + 1)) + (∑ j : Fin 1, (T.t 1 ^ 4) ^ ((j : ℕ) + 1))
      + ∑ j : Fin 0, (T.t 2 ^ 4) ^ ((j : ℕ) + 1)) = 1 + T.t 1 ^ 4
    simp
  · show 1 + ((∑ j : Fin 0, (T.t 0 ^ 4) ^ ((j : ℕ) + 1)) + (∑ j : Fin 0, (T.t 1 ^ 4) ^ ((j : ℕ) + 1))
      + ∑ j : Fin 1, (T.t 2 ^ 4) ^ ((j : ℕ) + 1)) = 1 + T.t 2 ^ 4
    simp

lemma one_add_pow_four_le_greedyArea (T : Triangle) (k : Fin 3) : 1 + T.t k ^ 4 ≤ greedyArea T 2 := by
  rw [← chainArea_single]
  exact chainArea_le_greedyArea T _

end Malfatti
