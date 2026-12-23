import Modules.General.Reduction
import Modules.Euclidean.Greedy

/-!
# The theorem, from the finite computations

If `OptimalInGasket m` is known for all `m ≤ N`, greedy packings of at most `N` discs are optimal, in the normal form
(`greedy_optimal`) and for discs in any triangle of the Euclidean plane (`greedyIsOptimal_of_gasket`).
-/

namespace Malfatti

lemma optimalInGasket_zero : OptimalInGasket 0 := fun _ _ _ _ i => i.elim0

theorem greedyIsOptimal_of_gasket {N : ℕ} (h : ∀ m ≤ N, OptimalInGasket m) {n : ℕ} (hn : n ≤ N) :
    Statement.GreedyIsOptimal n :=
  Statement.greedyIsOptimal_of_normalForm fun _ _ hD => (greedy_optimal h hD n hn).1

end Malfatti
