import Results.Greedy
import Modules.General.Certs.N6.All

/-!
# Six discs

The same method as in `Results.Greedy`, with 1102 certificates for the 2530 triangulations with six inner nodes. This file
is not part of the default build, because it takes much longer than everything else: `lake build Six`.
-/

namespace Malfatti

/-- **Greedy is optimal for up to six discs.** If discs are placed greedily in a triangle, the first `n ≤ 6` of them have
at least as much area as any `n` discs in the triangle that do not overlap. -/
theorem Statement.greedyIsOptimal_six {n : ℕ} (hn : n ≤ 6) : GreedyIsOptimal n := by
  refine greedyIsOptimal_of_gasket (N := 6) (fun m hm => ?_) hn
  rcases Nat.lt_or_eq_of_le hm with h | rfl
  · exact optimalInGasket (by omega)
  · exact Cert.optimalInGasket6

end Malfatti

#print axioms Malfatti.Statement.greedyIsOptimal_six
