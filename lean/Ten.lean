import N10.Main

/-!
# Ten discs, checked by the kernel

The second general method (`Modules/Cores/`), with a certificate for each of the 47,184 cores. The certificates
are in `N10/`, one theorem for every core, and Lean's kernel checks them. This file is not part of the default
build: `lake build Ten` (about two CPU hours), or `python3 scripts/fetch.py 10` for the compiled proofs.
-/

namespace Malfatti

/-- **Greedy is optimal for up to ten discs.** If discs are placed greedily in a triangle, the first `n ≤ 10` of
them have at least as much area as any `n` discs in the triangle that do not overlap. -/
theorem Statement.greedyIsOptimal_ten {n : ℕ} (hn : n ≤ 10) : GreedyIsOptimal n :=
  Cores.N10.greedyIsOptimal hn

end Malfatti

#print axioms Malfatti.Statement.greedyIsOptimal_ten
