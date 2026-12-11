import Definitions.Greedy
import Modules.Basic.Chain

/-!
# The best chain packing (the greedy packing up to four discs)

`greedyArea T n` (`Definitions.Greedy`) is the largest `chainArea` over the allocations of `n - 1`
corner discs (and `0` for `n = 0`). This file shows that the maximum is attained (`bestAllocation`),
that every chain packing has area at most `greedyArea` (`chainArea_le_greedyArea`), and that
`greedyPacking T n`, the chain packing for the best allocation, realises it (`greedyPacking_area`).
For `n ≤ 4` it is the greedy packing; that is an argument on paper, see `Definitions.Greedy`.
-/

namespace Malfatti

namespace Allocation

lemma sum_count {k : ℕ} (m : Allocation k) : ∑ i, m.count i + 1 = k + 1 := by
  simp [count, m.2]

end Allocation

lemma exists_bestAllocation (T : Triangle) (k : ℕ) :
    ∃ m ∈ (Finset.univ : Finset (Allocation k)), greedyArea T (k + 1) = chainArea T m.count :=
  Finset.exists_mem_eq_sup' Finset.univ_nonempty fun m : Allocation k => chainArea T m.count

/-- An allocation of `k` corner discs whose chain packing has the largest area. -/
noncomputable def bestAllocation (T : Triangle) (k : ℕ) : Allocation k :=
  (exists_bestAllocation T k).choose

lemma greedyArea_succ (T : Triangle) (k : ℕ) :
    greedyArea T (k + 1) = chainArea T (bestAllocation T k).count :=
  (exists_bestAllocation T k).choose_spec.2

lemma chainArea_le_greedyArea (T : Triangle) {k : ℕ} (m : Allocation k) :
    chainArea T m.count ≤ greedyArea T (k + 1) :=
  Finset.le_sup' (fun m : Allocation k => chainArea T m.count) (Finset.mem_univ m)

/-- The empty packing. -/
def Packing.empty (T : Triangle) : Packing T 0 where
  disc i := i.elim0
  radius_nonneg i := i.elim0
  inside i := i.elim0
  noOverlap i := i.elim0

/-- The best chain packing of `n` discs: the incircle plus the best allocation of `n - 1` corner discs
(for `n ≤ 4` the greedy packing, see `Definitions.Greedy`). -/
noncomputable def greedyPacking (T : Triangle) : (n : ℕ) → Packing T n
  | 0 => Packing.empty T
  | k + 1 => chainPacking T (bestAllocation T k).count (bestAllocation T k).sum_count

/-- The best chain packing `greedyPacking T n` realises `greedyArea T n`. -/
theorem greedyPacking_area (T : Triangle) (n : ℕ) : (greedyPacking T n).area = greedyArea T n := by
  cases n with
  | zero => simp [greedyPacking, greedyArea, Packing.area]
  | succ k => rw [greedyPacking, chainPacking_area, greedyArea_succ]

end Malfatti
