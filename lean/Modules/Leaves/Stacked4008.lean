import Modules.Leaves.Common
import Modules.Comparison.Config.Stacked

/-! # Leaf `Stacked4008`: contact types 4.008 and 4.010, from `Config.config4008_lt`. -/

namespace Malfatti

namespace Four

theorem stacked4008 : Leaf.Stacked4008 := by
  intro T P _ iI iP iQ iC X k Y hd hk hXY hI hP1 hPI hQ hQI hQP hC hCI
  rw [area_eq_of_distinct P hd]
  exact (Config.config4008_lt X hk hXY hI hP1.1 hP1.2 hPI hQ hQI hQP hC.1 hC.2 hCI
    (P.inside _) (P.radius_nonneg _) (P.inside _) (P.inside _) (P.radius_nonneg _)).le

end Four

end Malfatti
