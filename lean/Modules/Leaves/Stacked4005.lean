import Modules.Leaves.Common
import Modules.Comparison.Config.Stacked

/-! # Leaf `Stacked4005`: contact type 4.005, from `Config.config4005_lt`. -/

namespace Malfatti

namespace Four

theorem stacked4005 : Leaf.Stacked4005 := by
  intro T P _ iI iP iQ iD X k hd hk hI hP1 hPI hQ hQI hQP hD hDI hDQ
  rw [area_eq_of_distinct P hd]
  obtain ⟨-, -, -, -, hPD, -⟩ := hd
  exact (Config.config4005_lt X hk hI hP1.1 hP1.2 hPI hQ hQI hQP hD hDI hDQ
    (P.noOverlap hPD.symm) (P.inside _) (P.radius_nonneg _) (P.inside _) (P.inside _)
    (P.radius_nonneg _)).le

end Four

end Malfatti
