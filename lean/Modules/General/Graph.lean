import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Modules.General.GraphData

/-!
# The equations of a triangulation, in logarithmic form

For the numerical certificates a triangulation is a list of nodes: node `x < n` is a disc with label
`ℓ x = log √r_x`, and node `x ≥ n` a face with three discs `u, v, w` with label `log √R`, where
`R = √(r_u r_v r_w / (r_u + r_v + r_w))`. In these labels all equations have the same form,

  `∑ arctan (exp (c (ℓ y - ℓ x))) + ∑ 2 φ_X = π`,

with `c = 1` for a neighbour along a side and `c = 2` for a face. All terms increase in `ℓ y` and decrease in `ℓ x`;
this monotonicity is the basis of the certificates.
-/

namespace Malfatti

open Real

/-- The angle `φ_X`, with the corner given as a number. -/
def ang3 (φ : Fin 3 → ℝ) : ℕ → ℝ
  | 0 => φ 0
  | 1 => φ 1
  | _ => φ 2

/-- Left side of the equation of a node. -/
noncomputable def angleSum (φ : Fin 3 → ℝ) (ℓ : ℕ → ℝ) (nd : ℕ × List (ℕ × ℕ) × List ℕ) : ℝ :=
  (nd.2.1.map fun p => arctan (exp (p.2 * (ℓ p.1 - ℓ nd.1)))).sum + (nd.2.2.map fun X => 2 * ang3 φ X).sum

/-- `∑ √(r r')` over consecutive discs of a chain. -/
noncomputable def links (ℓ : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | a, b :: l => exp (ℓ a + ℓ b) + links ℓ b l

/-- The labels `ℓ` solve the equations of the graph `G` in the triangle with angles `φ`. -/
structure Graph.Solves (G : Graph) (n : ℕ) (φ : Fin 3 → ℝ) (ℓ : ℕ → ℝ) : Prop where
  /-- Radii are at most `1`. -/
  le : ∀ x < n, ℓ x ≤ 0
  /-- The half-angles at every node add up to `π`. -/
  node : ∀ nd ∈ G.nodes, angleSum φ ℓ nd = π
  /-- The length of side `2`. -/
  length : ∀ a l, G.chain = a :: l → (1 - exp (2 * ℓ a)) * tan (2 * φ 1)
    + (1 - exp (2 * ℓ ((a :: l).getLast (by simp)))) * tan (2 * φ 0) = 2 * links ℓ a l

end Malfatti
