import Modules.Comparison.GreedyThree

/-!
# Greedy-value bounds for four discs

Lower bounds for `greedyArea T 4` by the chain allocations of three corner discs: all three in one
corner (`triple_le`), two in one corner and one in another (`twoOne_le`), one in each corner
(`ones_le`). They are used by the leaf `ChainIncircle` of the `n = 4` case tree
(`Modules.Leaves.ChainIncircle`).

The names live in the namespace `Malfatti.Recursion`, where they were first written.
-/

namespace Malfatti

namespace Recursion

open Triangle

variable (T : Triangle)

/-! ### Chain allocations of three discs -/

namespace Allocation

/-- Three corner discs in corner `i`. -/
def triple (i : Fin 3) : Malfatti.Allocation 3 :=
  ⟨fun j => if j = i then 3 else 0, by fin_cases i <;> simp [Fin.sum_univ_three]⟩

/-- Two corner discs in corner `i`, one in corner `j ≠ i`. -/
def twoOne (i j : Fin 3) (h : i ≠ j) : Malfatti.Allocation 3 :=
  ⟨fun l => if l = i then 2 else if l = j then 1 else 0, by
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three]⟩

/-- One corner disc in each corner. -/
def ones : Malfatti.Allocation 3 := ⟨fun _ => 1, by simp⟩

end Allocation

lemma triple_le (i : Fin 3) : 1 + T.t i ^ 4 + T.t i ^ 8 + T.t i ^ 12 ≤ greedyArea T 4 := by
  have h := chainArea_le_greedyArea T (Allocation.triple i)
  have e : chainArea T (Allocation.triple i).count = 1 + T.t i ^ 4 + T.t i ^ 8 + T.t i ^ 12 := by
    simp only [chainArea, Fin.sum_univ_three, sum_fin_pow_succ]
    fin_cases i <;> simp [Malfatti.Allocation.count, Allocation.triple, Finset.sum_range_succ] <;> ring
  linarith

lemma twoOne_le (i j : Fin 3) (h : i ≠ j) :
    1 + T.t i ^ 4 + T.t i ^ 8 + T.t j ^ 4 ≤ greedyArea T 4 := by
  have hh := chainArea_le_greedyArea T (Allocation.twoOne i j h)
  have e : chainArea T (Allocation.twoOne i j h).count = 1 + T.t i ^ 4 + T.t i ^ 8 + T.t j ^ 4 := by
    simp only [chainArea, Fin.sum_univ_three, sum_fin_pow_succ]
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl h) <;>
      simp [Malfatti.Allocation.count, Allocation.twoOne, Finset.sum_range_succ] <;> ring
  linarith

lemma ones_le : 1 + T.t 0 ^ 4 + T.t 1 ^ 4 + T.t 2 ^ 4 ≤ greedyArea T 4 := by
  have h := chainArea_le_greedyArea T Allocation.ones
  have e : chainArea T Allocation.ones.count = 1 + T.t 0 ^ 4 + T.t 1 ^ 4 + T.t 2 ^ 4 := by
    simp only [chainArea, Fin.sum_univ_three, sum_fin_pow_succ]
    simp [Malfatti.Allocation.count, Allocation.ones]
    try ring
  linarith

end Recursion

end Malfatti
