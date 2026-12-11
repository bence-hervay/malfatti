import Modules.Leaves.Common
import Modules.Comparison.Config.Stacked

/-! # Leaf `Stacked4002`: contact type 4.002, from `Config.config4002_lt`. -/

namespace Malfatti

namespace Four

theorem stacked4002 : Leaf.Stacked4002 := by
  intro T P _ iI iP iP₂ iD X k hd hk hI hP1 hPI hP2 hP2P hD hDP hDP2
  rw [area_eq_of_distinct P hd]
  obtain ⟨-, hIP₂, -, -, -, -⟩ := hd
  exact (Config.config4002_lt X hk hI hP1.1 hP1.2 hPI hP2.1 hP2.2 hP2P (P.noOverlap hIP₂.symm)
    hD hDP hDP2 (P.inside _) (P.radius_nonneg _) (P.radius_nonneg _) (P.inside _)
    (P.radius_nonneg _)).le

end Four

end Malfatti
