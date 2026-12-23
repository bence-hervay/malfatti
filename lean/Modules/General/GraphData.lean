/-!
# Triangulations as data

The certificates contain the graphs in this form. This file, `TableData` and `Checker` use only Lean's core and not
Mathlib: every certificate file imports them, and this way it needs much less time and memory.
-/

namespace Malfatti

/-- A triangulation as used by the certificates. -/
structure Graph where
  /-- Each node `x` with the pairs `(y, c)` of its equation, and the corners it touches. -/
  nodes : List (Nat × List (Nat × Nat) × List Nat)
  /-- The discs touching side `2`, from corner `1` to corner `0`. -/
  chain : List Nat

end Malfatti
