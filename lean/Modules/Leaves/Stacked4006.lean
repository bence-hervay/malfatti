import Modules.Leaves.Common
import Modules.Comparison.Config.Stacked

/-! # Leaf `Stacked4006`: contact type 4.006, from `Config.config4006_lt`. -/

namespace Malfatti

namespace Four

theorem stacked4006 : Leaf.Stacked4006 := by
  intro T P _ iI iP iQ iD X k hd hk hI hP1 hPI hQ hQI hQP hDI hDP hDQ
  rw [area_eq_of_distinct P hd]
  exact (Config.config4006_lt X hk hI hP1.1 hP1.2 hPI hQ hQI hQP hDI hDP hDQ
    (P.inside _) (P.radius_nonneg _) (P.inside _)).le

end Four

end Malfatti
