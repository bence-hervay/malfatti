import Modules.Comparison.Basic

/-!
# Types 4.008 / 4.010: incircle + corner disc + gap disc + a corner disc elsewhere (four discs)

Contact types 4.008 and 4.010: the incircle, the first chain disc `P` of a corner `X` (radius `x²`,
`x = t_X`), the gap disc between the incircle, `P` and a side through `X` (radius `x² / (1 + x)²`), and the
first chain disc of another corner `Y` (radius `y²`). Area `1 + x⁴ + (x²/(1+x)²)² + y⁴`.
Numerically these have the smallest margin of all non-greedy rigid four-disc types, `0.72 %`, at
`t ≈ (0.657, 0.657, 0.432)`, over the whole shape space.

**Theorem** (`incircleGapCorner_lt_greedyArea`). This area is less than `greedyArea T 4`, for every shape and
every pair of distinct corners. It needs no heredity and no realisability: the inequality holds at every
shape.

Proof. A direct comparison. With `w = x/(1+x)`, the gap disc
`w²` is smaller than
* the second chain disc at `X` if `x (1 + x) > 1` (allocation `2 + 1 + 0` at `X, Y`);
* the first chain disc at the third corner `Z` if `z > w` (allocation `1 + 1 + 1`);
* the second chain disc at `Y` if `y² > w` (allocation `1 + 2 + 0` at `X, Y`).
If none of these holds, the angle sum `xy + yz + zx = 1` fails: `(1 - zx)² = y² (x + z)² ≤ w (x + z)²`,
which is worst at `z = w`, and there it contradicts `(1 + x - x²)² (1 + x) > x³ (2 + x)²` for `x² + x ≤ 1`.
-/

namespace Malfatti

namespace IncircleGapCorner

/-- The one-variable inequality `x³ (2 + x)² < (1 + x - x²)² (1 + x)` for `0 ≤ x`, `x² + x ≤ 1`. -/
lemma one_var {x : ℝ} (hx : 0 ≤ x) (hs : x ^ 2 + x ≤ 1) :
    x ^ 3 * (2 + x) ^ 2 < (1 + x - x ^ 2) ^ 2 * (1 + x) := by
  have hx1 : x ≤ 1 := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.2 hs), mul_nonneg (mul_nonneg hx hx) (sub_nonneg.2 hs),
    mul_nonneg (pow_nonneg hx 3) (sub_nonneg.2 hs), sq_nonneg (x - 1 / 2), pow_nonneg hx 4]

/-- If the gap disc is at least as large as all three alternatives, the angle sum fails. -/
lemma key {x y z : ℝ} (h : x * y + y * z + z * x = 1) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hs : x ^ 2 + x ≤ 1) (hz' : z * (1 + x) ≤ x) (hy' : y ^ 2 * (1 + x) ≤ x) : False := by
  have h1x : 0 < 1 + x := by linarith
  -- `y (x + z) = 1 - z x`, squared
  have e : (1 - z * x) ^ 2 = y ^ 2 * (x + z) ^ 2 := by
    linear_combination (-(1 - z * x + y * (x + z))) * h
  have h2 : (1 - z * x) ^ 2 * (1 + x) ≤ x * (x + z) ^ 2 := by
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right hy' (sq_nonneg (x + z))]
  -- multiply by `(1 + x)²` and write `u = z (1 + x) ≤ x`
  set u := z * (1 + x) with hu
  have hu0 : 0 ≤ u := by positivity
  have h4 : (1 + x - u * x) ^ 2 * (1 + x) ≤ x * (x * (1 + x) + u) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (1 + x))
    calc (1 + x - u * x) ^ 2 * (1 + x) = (1 - z * x) ^ 2 * (1 + x) * (1 + x) ^ 2 := by
          rw [hu]; ring
      _ ≤ x * (x + z) ^ 2 * (1 + x) ^ 2 := this
      _ = x * (x * (1 + x) + u) ^ 2 := by rw [hu]; ring
  have hA : 1 + x - x * x ≤ 1 + x - u * x := by nlinarith
  have hA0 : 0 ≤ 1 + x - x * x := by nlinarith
  have hB : x * (1 + x) + u ≤ x * (2 + x) := by nlinarith
  have h3 : (1 + x - x ^ 2) ^ 2 * (1 + x) ≤ x ^ 3 * (2 + x) ^ 2 :=
    calc (1 + x - x ^ 2) ^ 2 * (1 + x) = (1 + x - x * x) ^ 2 * (1 + x) := by ring
      _ ≤ (1 + x - u * x) ^ 2 * (1 + x) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hA 2) h1x.le
      _ ≤ x * (x * (1 + x) + u) ^ 2 := h4
      _ ≤ x * (x * (2 + x)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB 2) hx
      _ = x ^ 3 * (2 + x) ^ 2 := by ring
  linarith [one_var hx hs]

/-- **The comparison in coordinates.** `x, y, z` are the `t`-values of `X, Y` and the third corner, and `G`
dominates the three chain allocations `2 + 1 + 0`, `1 + 1 + 1`, `1 + 2 + 0` (counts at `X, Y, Z`). -/
theorem area_lt {x y z G : ℝ} (h : x * y + y * z + z * x = 1) (hx : 0 < x) (hz : 0 < z)
    (G1 : 1 + x ^ 4 + x ^ 8 + y ^ 4 ≤ G) (G2 : 1 + x ^ 4 + y ^ 4 + z ^ 4 ≤ G)
    (G3 : 1 + x ^ 4 + y ^ 4 + y ^ 8 ≤ G) :
    1 + x ^ 4 + (x ^ 2 / (1 + x) ^ 2) ^ 2 + y ^ 4 < G := by
  have h1x : 0 < 1 + x := by linarith
  have hg : (x ^ 2 / (1 + x) ^ 2) ^ 2 = (x / (1 + x)) ^ 4 := by rw [← div_pow]; ring
  have hw0 : 0 ≤ x / (1 + x) := by positivity
  rw [hg]
  have four : (4 : ℕ) ≠ 0 := by norm_num
  rcases lt_or_ge 1 (x ^ 2 + x) with hA | hA
  · have hw : x / (1 + x) < x ^ 2 := by rw [div_lt_iff₀ h1x]; nlinarith
    have := pow_lt_pow_left₀ hw hw0 four
    have e : (x ^ 2) ^ 4 = x ^ 8 := by ring
    linarith
  rcases lt_or_ge x (z * (1 + x)) with hB | hB
  · have hw : x / (1 + x) < z := by rw [div_lt_iff₀ h1x]; linarith
    have := pow_lt_pow_left₀ hw hw0 four
    linarith
  rcases lt_or_ge x (y ^ 2 * (1 + x)) with hC | hC
  · have hw : x / (1 + x) < y ^ 2 := by rw [div_lt_iff₀ h1x]; linarith
    have := pow_lt_pow_left₀ hw hw0 four
    have e : (y ^ 2) ^ 4 = y ^ 8 := by ring
    linarith
  exact (key h hx.le hz.le hA hB hC).elim

/-- Any allocation of three corner discs, given by its counts, is at most greedy. -/
lemma alloc_le (T : Triangle) (p q r : ℕ) (h : p + q + r = 3) :
    1 + chainSum (T.t 0) p + chainSum (T.t 1) q + chainSum (T.t 2) r ≤ greedyArea T 4 := by
  have := chainArea_le_greedyArea T
    (Allocation.mk3 ⟨p, by omega⟩ ⟨q, by omega⟩ ⟨r, by omega⟩ h)
  rw [chainArea_eq_chainSum, Fin.sum_univ_three] at this
  simpa [Allocation.count, Allocation.mk3, add_assoc] using this

end IncircleGapCorner

/-- Area of types 4.008 / 4.010 (over `π`): incircle, first chain disc of `X`, the gap disc next to it,
and the first chain disc of `Y`. -/
noncomputable def incircleGapCornerArea (T : Triangle) (X Y : Fin 3) : ℝ :=
  1 + T.t X ^ 4 + (T.t X ^ 2 / (1 + T.t X) ^ 2) ^ 2 + T.t Y ^ 4

open IncircleGapCorner in
/-- **Types 4.008 / 4.010 are never optimal**: for distinct corners `X ≠ Y` the arrangement has less area than
the best chain packing of four discs (`greedyArea T 4`). -/
theorem incircleGapCorner_lt_greedyArea (T : Triangle) {X Y : Fin 3} (hXY : X ≠ Y) :
    incircleGapCornerArea T X Y < greedyArea T 4 := by
  have hs := T.angle_sum
  have h0 := T.pos 0; have h1 := T.pos 1; have h2 := T.pos 2
  have c0 := chainSum_zero; have c1 := chainSum_one; have c2 := chainSum_two
  unfold incircleGapCornerArea
  obtain rfl | rfl | rfl : X = 0 ∨ X = 1 ∨ X = 2 := by fin_cases X <;> simp
  all_goals obtain rfl | rfl | rfl : Y = 0 ∨ Y = 1 ∨ Y = 2 := by fin_cases Y <;> simp
  all_goals first | exact absurd rfl hXY | skip
  · exact area_lt (z := T.t 2) (by linear_combination hs) h0 h2
      (by linarith [alloc_le T 2 1 0 rfl, c2 (T.t 0), c1 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 1 1 1 rfl, c1 (T.t 0), c1 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 1 2 0 rfl, c1 (T.t 0), c2 (T.t 1), c0 (T.t 2)])
  · exact area_lt (z := T.t 1) (by linear_combination hs) h0 h1
      (by linarith [alloc_le T 2 0 1 rfl, c2 (T.t 0), c0 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 1 1 1 rfl, c1 (T.t 0), c1 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 1 0 2 rfl, c1 (T.t 0), c0 (T.t 1), c2 (T.t 2)])
  · exact area_lt (z := T.t 2) (by linear_combination hs) h1 h2
      (by linarith [alloc_le T 1 2 0 rfl, c1 (T.t 0), c2 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 1 1 1 rfl, c1 (T.t 0), c1 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 2 1 0 rfl, c2 (T.t 0), c1 (T.t 1), c0 (T.t 2)])
  · exact area_lt (z := T.t 0) (by linear_combination hs) h1 h0
      (by linarith [alloc_le T 0 2 1 rfl, c0 (T.t 0), c2 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 1 1 1 rfl, c1 (T.t 0), c1 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 0 1 2 rfl, c0 (T.t 0), c1 (T.t 1), c2 (T.t 2)])
  · exact area_lt (z := T.t 1) (by linear_combination hs) h2 h1
      (by linarith [alloc_le T 1 0 2 rfl, c1 (T.t 0), c0 (T.t 1), c2 (T.t 2)])
      (by linarith [alloc_le T 1 1 1 rfl, c1 (T.t 0), c1 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 2 0 1 rfl, c2 (T.t 0), c0 (T.t 1), c1 (T.t 2)])
  · exact area_lt (z := T.t 0) (by linear_combination hs) h2 h0
      (by linarith [alloc_le T 0 1 2 rfl, c0 (T.t 0), c1 (T.t 1), c2 (T.t 2)])
      (by linarith [alloc_le T 1 1 1 rfl, c1 (T.t 0), c1 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 0 2 1 rfl, c0 (T.t 0), c2 (T.t 1), c1 (T.t 2)])

end Malfatti
