import Modules.Leaves.Common
import Modules.Comparison.Config.Stacked

/-! # Leaf `Stacked4007`: contact type 4.007, from `Config.config4007_lt`. -/

namespace Malfatti

namespace Four

theorem stacked4007 : Leaf.Stacked4007 := by
  intro T P _ iI iP iQ iQ' X hd hI hP1 hPI hQ hQI hQP hQ' hQ'I hQ'P
  rw [area_eq_of_distinct P hd]
  exact (Config.config4007_lt X hI hP1.1 hP1.2 hPI hQ hQI hQP hQ' hQ'I hQ'P
    (P.inside _) (P.radius_nonneg _) (P.inside _) (P.inside _)).le

end Four

end Malfatti
