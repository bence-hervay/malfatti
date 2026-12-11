import Modules.Comparison.Goldberg
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype

/-!
# Greedy-value bounds for three discs, and the gap disc

Lower bounds for `greedyArea T 3` by chain allocations (`double_le`: two corner discs in corner `i`;
`two_corners_le`: one disc in each of two corners), and the comparison of the **gap disc** with the
chain discs. The gap disc of corner `c` lies between the incircle, the first chain disc of `c` and a
side of `c`; its radius is `gapRadius t_c = t_c² / (1 + t_c)²`.

* `gap_le'`: with `g = t_c / (1 + t_c)`, either `g ≤ t_c²`, or `g ≤ t_{c+1}`, or `g ≤ t_{c+2}`. By
  contradiction with the angle relation `t y + y z + z t = 1`.
* `cornerTwo_value_le`: `1 + t⁴ + max (t⁸, g²) ≤ greedyArea T 3`, used for the incircle branch of
  `n = 3` (`Modules.Three.Side`).

The names live in the namespace `Malfatti.Recursion`, where they were first written.
-/

namespace Malfatti

namespace Recursion

open Triangle

variable (T : Triangle)

/-! ### The gap disc -/

/-- Radius (over the inradius) of the gap disc between the incircle, the first chain disc of a corner
with coordinate `t` and a side: `t² / (1 + t)²`. -/
noncomputable def gapRadius (t : ℝ) : ℝ := t ^ 2 / (1 + t) ^ 2

/-! ### Chain allocations of two corner discs -/

namespace Allocation

/-- Both corner discs in corner `i`. -/
def double (i : Fin 3) : Malfatti.Allocation 2 :=
  ⟨fun j => if j = i then 2 else 0, by fin_cases i <;> simp [Fin.sum_univ_three]⟩

end Allocation

lemma chainArea_double (i : Fin 3) :
    chainArea T (Allocation.double i).count = 1 + T.t i ^ 4 + T.t i ^ 8 := by
  simp only [chainArea, Fin.sum_univ_three, sum_fin_pow_succ]
  fin_cases i <;> simp [Malfatti.Allocation.count, Allocation.double, Finset.sum_range_succ] <;> ring

lemma two_corners_le (i : Fin 3) :
    1 + T.t (i + 1) ^ 4 + T.t (i + 2) ^ 4 ≤ greedyArea T 3 := by
  rw [← chainArea_skip]; exact chainArea_le_greedyArea T _

lemma double_le (i : Fin 3) : 1 + T.t i ^ 4 + T.t i ^ 8 ≤ greedyArea T 3 := by
  rw [← chainArea_double]; exact chainArea_le_greedyArea T _

/-! ### The gap disc never beats greedy -/

/-- **The gap disc never beats greedy** (contact type 3.02): with `g = t_c / (1 + t_c)`, either
`g ≤ t_c²` or `g ≤ t_{c+1}` or `g ≤ t_{c+2}`. (Same statement as `Triangle.gap_le`.) -/
lemma gap_le' (c : Fin 3) :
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
  have hab := mul_lt_mul'' ha hb (mul_pos h1 h1t).le (mul_pos h2 h1t).le
  have key : (1 + t) ^ 2 * (t * a + a * b + b * t) < t ^ 2 * (3 + 2 * t) := by
    nlinarith [mul_lt_mul_of_pos_left ha (mul_pos ht0 h1t), mul_lt_mul_of_pos_left hb (mul_pos ht0 h1t)]
  rw [hs] at key
  nlinarith [mul_pos ht0 (sub_pos.2 hbig)]

/-- In squared form: the gap disc's area `gapRadius² = g⁴` is at most `t_c⁸`, `t_{c+1}⁴` or `t_{c+2}⁴`. -/
lemma gapRadius_sq_le (c : Fin 3) :
    gapRadius (T.t c) ^ 2 ≤ T.t c ^ 8 ∨ gapRadius (T.t c) ^ 2 ≤ T.t (c + 1) ^ 4 ∨
      gapRadius (T.t c) ^ 2 ≤ T.t (c + 2) ^ 4 := by
  have hg : gapRadius (T.t c) ^ 2 = (T.t c / (1 + T.t c)) ^ 4 := by
    unfold gapRadius; rw [div_pow, div_pow]; ring
  have h0 : 0 ≤ T.t c / (1 + T.t c) := div_nonneg (T.pos c).le (by linarith [T.pos c])
  rw [hg]
  rcases gap_le' T c with h | h | h
  · left; have := pow_le_pow_left₀ h0 h 4; rw [← pow_mul] at this; simpa using this
  · right; left; exact pow_le_pow_left₀ h0 h 4
  · right; right; exact pow_le_pow_left₀ h0 h 4

/-- The incircle, the first chain disc of corner `i` and the larger of the second chain disc and the
gap disc of that corner never beat greedy for three discs: `1 + t⁴ + max (t⁸, g²) ≤ greedyArea T 3`. -/
lemma cornerTwo_value_le (i : Fin 3) :
    1 + (T.t i ^ 4 + max (T.t i ^ 8) (gapRadius (T.t i) ^ 2)) ≤ greedyArea T 3 := by
  have hd := double_le T i
  rcases le_total (T.t i ^ 8) (gapRadius (T.t i) ^ 2) with hm | hm
  · rw [max_eq_right hm]
    have s1 := two_corners_le T (i + 1)
    have s2 := two_corners_le T (i + 2)
    simp only [fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
      fin3_add_two_add_two] at s1 s2
    rcases gapRadius_sq_le T i with h | h | h <;> linarith
  · rw [max_eq_left hm]; linarith

end Recursion

end Malfatti
