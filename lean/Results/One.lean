import Definitions.Melissen
import Definitions.Euclidean
import Modules.Basic.Greedy
import Modules.Euclidean.Bridge

/-!
# One disc

The largest disc in a triangle is its incircle. In the normal form (inradius `1`) every disc has radius
at most `1`: add the three containment inequalities `⟪u i, c⟫ + r ≤ 1` with the positive weights
`sin (4 φᵢ)`; the weighted normals sum to zero, so the centre drops out (`Disc.radius_le_one`). The
incircle alone is the chain packing with no corner discs, so its area `1` is at most `greedyArea T 1`.
-/

namespace Malfatti

/-- **Melissen's conjecture for one disc**: the incircle is the largest disc in a triangle. -/
theorem melissen_one : MelissenConjecture 1 := by
  intro T P
  calc P.area ≤ 1 := P.area_le_one
    _ = chainArea T (Allocation.allInFirst 0).count := by
        have h0 : ∀ i, (Allocation.allInFirst 0).count i = 0 := fun i => by
          have := ((Allocation.allInFirst 0).1 i).isLt
          simp only [Allocation.count]; omega
        have hz : ∑ i, ∑ j : Fin ((Allocation.allInFirst 0).count i), (T.t i ^ 4) ^ ((j : ℕ) + 1)
            = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => absurd j.2 (by have := h0 i; omega)
        simp [chainArea, hz]
    _ ≤ greedyArea T 1 := chainArea_le_greedyArea T _

end Malfatti

namespace Malfatti.Statement

/-- **Melissen's conjecture for one disc, Euclidean form**: a closed disc in a triangle `ABC` of
inradius `ρ` has area at most `π ρ²`. -/
theorem euclideanMelissen_one : EuclideanMelissen 1 :=
  euclideanMelissen_of_melissenConjecture melissen_one

end Malfatti.Statement
