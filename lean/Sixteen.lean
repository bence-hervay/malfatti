import N16.Main

/-!
# Sixteen discs, checked by compiled code

The same method as in `Ten.lean`, but the checks for the cores are run by compiled code (`native_decide`) and
not by the kernel. So this theorem depends on 968 more axioms, one for every use of `native_decide`: 961 units
in `N16/Units`, and 7 in `N16/Ends.lean` which say that no unit is missing. For this theorem one has to trust
Lean's compiler, too. This file is not part of the default build: `lake build Sixteen` takes about 350 CPU
hours, `python3 scripts/fetch.py 16` fetches the compiled proofs.
-/

namespace Malfatti

/-- **Greedy is optimal for up to sixteen discs** (with `native_decide`). If discs are placed greedily in a
triangle, the first `n ≤ 16` of them have at least as much area as any `n` discs in the triangle that do not
overlap. -/
theorem Statement.greedyIsOptimal_sixteen {n : ℕ} (hn : n ≤ 16) : GreedyIsOptimal n :=
  Cores.N16.greedyIsOptimal hn

end Malfatti

#print axioms Malfatti.Statement.greedyIsOptimal_sixteen
