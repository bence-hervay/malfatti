import Modules.Comparison.IncircleGapCorner

/-!
# The stacked incircle types 4.001, 4.002, 4.004–4.007 (four discs)

All of these contain the incircle `I` and the first chain disc `P₁` of one corner `X` (radius `x²`, `x = t_X`),
and the other two discs sit in the corner region of `X`. Write `g = x² / (1 + x)²` for the gap disc between
`I`, `P₁` and a side, and `w = x / (1 + x)`, so `g = w²`.

* 4.007: both gap discs, area `1 + x⁴ + 2 g²`.
* 4.001, 4.005, 4.006: one gap disc and a disc `d` in the gap region next to it (Ford cusp discs of radius
  `x²/(2+x)²`, `x²/(1+2x)²`, or the Descartes interstice disc); in all three `d ≤ g`.
* 4.004: `P₁`, `P₂` (radius `x⁴`) and the gap disc `g`; 4.002: `P₁`, `P₂` and the gap disc between `P₁`, `P₂`
  and a side, of radius `x² g ≤ g`.

**Theorems.** `gapPair_lt_greedyArea`: `1 + x⁴ + g² + d² < greedyArea T 4` whenever `0 ≤ d ≤ g`.
`chainGap_lt_greedyArea`: `1 + x⁴ + x⁸ + d² < greedyArea T 4` whenever `0 ≤ d ≤ g`.
Numerically the margins are `≥ 5.59 %` and `≥ 1.15 %` (4.004, at `t ≈ (0.786, 0.486, 0.486)`).

These are direct comparisons, valid at every shape: no heredity, no realisability. The proofs are case
splits. `g² + d² ≤ 2 w⁴` is beaten by two chain discs whenever `w` is
below both of their radii^(1/2); the cases where no pair of chain discs works contradict the angle sum
(`IncircleGapCorner.key`, and `key₂` below).
-/

namespace Malfatti

namespace StackedIncircle

open IncircleGapCorner

/-- If `w = x/(1+x)` is at least `x³`, `y` and `z`, the angle sum fails. -/
lemma key₂ {x y z : ℝ} (h : x * y + y * z + z * x = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hF : x ^ 3 * (1 + x) ≤ x) (hy' : y * (1 + x) ≤ x) (hz' : z * (1 + x) ≤ x) : False := by
  have h1x : 0 ≤ 1 + x := by linarith
  have e : (1 + x) ^ 2 = x * (1 + x) * (y * (1 + x)) + y * (1 + x) * (z * (1 + x))
      + z * (1 + x) * (x * (1 + x)) := by linear_combination (-(1 + x) ^ 2) * h
  have hy0 : 0 ≤ y * (1 + x) := by positivity
  have hz0 : 0 ≤ z * (1 + x) := by positivity
  have b1 := mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ x * (1 + x))
  have b2 := mul_le_mul hy' hz' hz0 hx
  have b3 := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ x * (1 + x))
  have hb : (1 + x) ^ 2 ≤ 2 * x ^ 2 * (1 + x) + x ^ 2 := by nlinarith
  have hx2 : 2 * x ^ 2 ≤ x := by nlinarith [mul_le_mul_of_nonneg_left hb hx]
  nlinarith

/-- **Two discs in the gap regions** (4.001, 4.005–4.007), in coordinates. -/
theorem gapPair_lt {x y z d G : ℝ} (h : x * y + y * z + z * x = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hy1 : y ≤ 1) (hz1 : z ≤ 1) (hd0 : 0 ≤ d) (hd : d ≤ x ^ 2 / (1 + x) ^ 2)
    (Gxx : 1 + x ^ 4 + x ^ 8 + x ^ 12 ≤ G) (Gxy : 1 + x ^ 4 + x ^ 8 + y ^ 4 ≤ G)
    (Gxz : 1 + x ^ 4 + x ^ 8 + z ^ 4 ≤ G) (Gyz : 1 + x ^ 4 + y ^ 4 + z ^ 4 ≤ G)
    (Gyy : 1 + x ^ 4 + y ^ 4 + y ^ 8 ≤ G) (Gzz : 1 + x ^ 4 + z ^ 4 + z ^ 8 ≤ G) :
    1 + x ^ 4 + (x ^ 2 / (1 + x) ^ 2) ^ 2 + d ^ 2 < G := by
  have h1x : 0 < 1 + x := by linarith
  have hg : x ^ 2 / (1 + x) ^ 2 = (x / (1 + x)) ^ 2 := by rw [div_pow]
  set w := x / (1 + x) with hw
  have hw0 : 0 ≤ w := by positivity
  rw [hg] at hd ⊢
  have hd2 : d ^ 2 ≤ w ^ 4 := by
    have := pow_le_pow_left₀ hd0 hd 2; rw [← pow_mul] at this; exact this
  have e4 : (w ^ 2) ^ 2 = w ^ 4 := by ring
  rw [e4]
  -- `w < a` iff `x < a (1 + x)`
  have lt_of : ∀ a : ℝ, x < a * (1 + x) → w ^ 4 < a ^ 4 := fun a ha =>
    pow_lt_pow_left₀ (by rw [hw, div_lt_iff₀ h1x]; exact ha) hw0 (by norm_num)
  have e8 : ∀ a : ℝ, (a ^ 2) ^ 4 = a ^ 8 := fun a => by ring
  have e12 : (x ^ 3) ^ 4 = x ^ 12 := by ring
  rcases lt_or_ge x (x ^ 2 * (1 + x)) with hA | hA
  · -- `w < x²`: the second chain disc at `X` beats one of the two
    have hA' := lt_of _ hA; rw [e8] at hA'
    rcases lt_or_ge x (y * (1 + x)) with hB | hB
    · have := lt_of _ hB; linarith
    rcases lt_or_ge x (z * (1 + x)) with hC | hC
    · have := lt_of _ hC; linarith
    rcases lt_or_ge x (x ^ 3 * (1 + x)) with hF | hF
    · have := lt_of _ hF; rw [e12] at this; linarith
    exact (key₂ h hx.le hy.le hz.le hF hB hC).elim
  · -- `w ≥ x²`, i.e. `x² + x ≤ 1`
    have hs : x ^ 2 + x ≤ 1 := by nlinarith
    rcases lt_or_ge x (y ^ 2 * (1 + x)) with hD | hD
    · have h8 := lt_of _ hD; rw [e8] at h8
      have h4 := lt_of y (lt_of_lt_of_le hD (by nlinarith)); linarith
    rcases lt_or_ge x (z ^ 2 * (1 + x)) with hE | hE
    · have h8 := lt_of _ hE; rw [e8] at h8
      have h4 := lt_of z (lt_of_lt_of_le hE (by nlinarith)); linarith
    rcases le_total (z * (1 + x)) x with hC | hC
    · exact (key h hx.le hz.le hs hC hD).elim
    rcases le_total (y * (1 + x)) x with hB | hB
    · exact (key (by linear_combination h) hx.le hy.le hs hB hE).elim
    rcases hC.lt_or_eq with hC | hC
    · rcases hB.lt_or_eq with hB | hB
      · have := lt_of _ hB; have := lt_of _ hC; linarith
      · exact (key (by linear_combination h) hx.le hy.le hs hB.ge hE).elim
    · exact (key h hx.le hz.le hs hC.ge hD).elim

/-- **Two chain discs and a disc no larger than the gap disc** (4.002, 4.004), in coordinates. -/
theorem chainGap_lt {x y z d G : ℝ} (h : x * y + y * z + z * x = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd0 : 0 ≤ d) (hd : d ≤ x ^ 2 / (1 + x) ^ 2)
    (Gxx : 1 + x ^ 4 + x ^ 8 + x ^ 12 ≤ G) (Gxy : 1 + x ^ 4 + x ^ 8 + y ^ 4 ≤ G)
    (Gxz : 1 + x ^ 4 + x ^ 8 + z ^ 4 ≤ G) :
    1 + x ^ 4 + x ^ 8 + d ^ 2 < G := by
  have h1x : 0 < 1 + x := by linarith
  have hg : x ^ 2 / (1 + x) ^ 2 = (x / (1 + x)) ^ 2 := by rw [div_pow]
  set w := x / (1 + x) with hw
  have hw0 : 0 ≤ w := by positivity
  rw [hg] at hd
  have hd2 : d ^ 2 ≤ w ^ 4 := by
    have := pow_le_pow_left₀ hd0 hd 2; rw [← pow_mul] at this; exact this
  have lt_of : ∀ a : ℝ, x < a * (1 + x) → w ^ 4 < a ^ 4 := fun a ha =>
    pow_lt_pow_left₀ (by rw [hw, div_lt_iff₀ h1x]; exact ha) hw0 (by norm_num)
  rcases lt_or_ge x (x ^ 3 * (1 + x)) with hF | hF
  · have := lt_of _ hF
    have e12 : (x ^ 3) ^ 4 = x ^ 12 := by ring
    linarith
  rcases lt_or_ge x (y * (1 + x)) with hB | hB
  · have := lt_of _ hB; linarith
  rcases lt_or_ge x (z * (1 + x)) with hC | hC
  · have := lt_of _ hC; linarith
  exact (key₂ h hx.le hy.le hz.le hF hB hC).elim

end StackedIncircle

open IncircleGapCorner StackedIncircle in
/-- **Types 4.001, 4.005, 4.006, 4.007 are never optimal**: the incircle, the first chain disc of a corner `X`,
the gap disc `g` next to it and any further disc of radius `d ≤ g` have less area than greedy. -/
theorem gapPair_lt_greedyArea (T : Triangle) (X : Fin 3) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ T.t X ^ 2 / (1 + T.t X) ^ 2) :
    1 + T.t X ^ 4 + (T.t X ^ 2 / (1 + T.t X) ^ 2) ^ 2 + d ^ 2 < greedyArea T 4 := by
  have hs := T.angle_sum
  have h0 := T.pos 0; have h1 := T.pos 1; have h2 := T.pos 2
  have l0 := (T.lt_one 0).le; have l1 := (T.lt_one 1).le; have l2 := (T.lt_one 2).le
  have c0 := chainSum_zero; have c1 := chainSum_one; have c2 := chainSum_two; have c3 := chainSum_three
  obtain rfl | rfl | rfl : X = 0 ∨ X = 1 ∨ X = 2 := by fin_cases X <;> simp
  · exact gapPair_lt (y := T.t 1) (z := T.t 2) (by linear_combination hs) h0 h1 h2 l1 l2 hd0 hd
      (by linarith [alloc_le T 3 0 0 rfl, c3 (T.t 0), c0 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 2 1 0 rfl, c2 (T.t 0), c1 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 2 0 1 rfl, c2 (T.t 0), c0 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 1 1 1 rfl, c1 (T.t 0), c1 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 1 2 0 rfl, c1 (T.t 0), c2 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 1 0 2 rfl, c1 (T.t 0), c0 (T.t 1), c2 (T.t 2)])
  · exact gapPair_lt (y := T.t 0) (z := T.t 2) (by linear_combination hs) h1 h0 h2 l0 l2 hd0 hd
      (by linarith [alloc_le T 0 3 0 rfl, c0 (T.t 0), c3 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 1 2 0 rfl, c1 (T.t 0), c2 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 0 2 1 rfl, c0 (T.t 0), c2 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 1 1 1 rfl, c1 (T.t 0), c1 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 2 1 0 rfl, c2 (T.t 0), c1 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 0 1 2 rfl, c0 (T.t 0), c1 (T.t 1), c2 (T.t 2)])
  · exact gapPair_lt (y := T.t 0) (z := T.t 1) (by linear_combination hs) h2 h0 h1 l0 l1 hd0 hd
      (by linarith [alloc_le T 0 0 3 rfl, c0 (T.t 0), c0 (T.t 1), c3 (T.t 2)])
      (by linarith [alloc_le T 1 0 2 rfl, c1 (T.t 0), c0 (T.t 1), c2 (T.t 2)])
      (by linarith [alloc_le T 0 1 2 rfl, c0 (T.t 0), c1 (T.t 1), c2 (T.t 2)])
      (by linarith [alloc_le T 1 1 1 rfl, c1 (T.t 0), c1 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 2 0 1 rfl, c2 (T.t 0), c0 (T.t 1), c1 (T.t 2)])
      (by linarith [alloc_le T 0 2 1 rfl, c0 (T.t 0), c2 (T.t 1), c1 (T.t 2)])

open IncircleGapCorner StackedIncircle in
/-- **Types 4.002, 4.004 are never optimal**: the incircle, the first two chain discs of a corner `X` and any
disc of radius `d ≤ g = x²/(1+x)²` have less area than greedy. -/
theorem chainGap_lt_greedyArea (T : Triangle) (X : Fin 3) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ T.t X ^ 2 / (1 + T.t X) ^ 2) :
    1 + T.t X ^ 4 + T.t X ^ 8 + d ^ 2 < greedyArea T 4 := by
  have hs := T.angle_sum
  have h0 := T.pos 0; have h1 := T.pos 1; have h2 := T.pos 2
  have c0 := chainSum_zero; have c1 := chainSum_one; have c2 := chainSum_two; have c3 := chainSum_three
  obtain rfl | rfl | rfl : X = 0 ∨ X = 1 ∨ X = 2 := by fin_cases X <;> simp
  · exact chainGap_lt (y := T.t 1) (z := T.t 2) (by linear_combination hs) h0 h1 h2 hd0 hd
      (by linarith [alloc_le T 3 0 0 rfl, c3 (T.t 0), c0 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 2 1 0 rfl, c2 (T.t 0), c1 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 2 0 1 rfl, c2 (T.t 0), c0 (T.t 1), c1 (T.t 2)])
  · exact chainGap_lt (y := T.t 0) (z := T.t 2) (by linear_combination hs) h1 h0 h2 hd0 hd
      (by linarith [alloc_le T 0 3 0 rfl, c0 (T.t 0), c3 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 1 2 0 rfl, c1 (T.t 0), c2 (T.t 1), c0 (T.t 2)])
      (by linarith [alloc_le T 0 2 1 rfl, c0 (T.t 0), c2 (T.t 1), c1 (T.t 2)])
  · exact chainGap_lt (y := T.t 0) (z := T.t 1) (by linear_combination hs) h2 h0 h1 hd0 hd
      (by linarith [alloc_le T 0 0 3 rfl, c0 (T.t 0), c0 (T.t 1), c3 (T.t 2)])
      (by linarith [alloc_le T 1 0 2 rfl, c1 (T.t 0), c0 (T.t 1), c2 (T.t 2)])
      (by linarith [alloc_le T 0 1 2 rfl, c0 (T.t 0), c1 (T.t 1), c2 (T.t 2)])

end Malfatti
