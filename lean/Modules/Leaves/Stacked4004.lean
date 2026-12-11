import Modules.Leaves.Common
import Modules.Comparison.Config.Stacked

/-! # Leaf `Stacked4004`: contact type 4.004, from `Config.config4004_lt`. -/

namespace Malfatti

namespace Four

theorem stacked4004 : Leaf.Stacked4004 := by
  intro T P _ iI iP iP₂ iQ X k hd hk hI hP1 hPI hP2 hP2P hQ hQI hQP
  rw [area_eq_of_distinct P hd]
  obtain ⟨-, hIP₂, -, -, -, -⟩ := hd
  exact (Config.config4004_lt X hk hI hP1.1 hP1.2 hPI hP2.1 hP2.2 hP2P (P.noOverlap hIP₂.symm)
    hQ hQI hQP (P.inside _) (P.radius_nonneg _) (P.radius_nonneg _) (P.inside _)).le

end Four

end Malfatti
