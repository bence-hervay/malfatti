import Modules.Leaves.Common
import Modules.Comparison.Config.Stacked

/-! # Leaf `Stacked4001`: contact type 4.001, from `Config.config4001_lt`. -/

namespace Malfatti

namespace Four

theorem stacked4001 : Leaf.Stacked4001 := by
  intro T P _ iI iP iQ iD X k hd hk hI hP1 hPI hQ hQI hQP hD hDP hDQ
  rw [area_eq_of_distinct P hd]
  obtain ⟨-, -, hID, -, -, -⟩ := hd
  exact (Config.config4001_lt X hk hI hP1.1 hP1.2 hPI hQ hQI hQP hD hDP hDQ
    (P.noOverlap hID.symm) (P.inside _) (P.radius_nonneg _) (P.inside _) (P.radius_nonneg _)).le

end Four

end Malfatti
