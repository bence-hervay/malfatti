/-!
# Cores as data

Without Mathlib, because the search and the checker that use it are compiled.
-/

namespace Malfatti

namespace Cores

/-- A core as the search finds it. Nodes are numbers: `0, 1, 2` are the outer nodes, `3, …, k + 2` the discs. The edges between outer nodes are not in the
list, every other edge is there once (in one direction), and so is every face except the outer one (as a cyclic triple). -/
structure Leaf where
  k : Nat
  edges : List (Nat × Nat)
  faces : List (Nat × Nat × Nat)

end Cores

end Malfatti
