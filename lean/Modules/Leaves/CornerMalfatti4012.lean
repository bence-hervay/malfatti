import Modules.Leaves.Common
import Modules.Comparison.Config.CornerMalfatti

/-! # Leaf `CornerMalfatti4012`: contact type 4.012, from `Config.config4012_lt`. -/

namespace Malfatti

namespace Four

theorem cornerMalfatti4012 : Leaf.CornerMalfatti4012 := by
  intro T P _ iI iC iE₁ iE₂ X hd hI hC hE₁ hE₁I hE₁C hE₂ hE₂I hE₂C hE
  rw [area_eq_of_distinct P hd]
  obtain ⟨hIC, -, -, -, -, -⟩ := hd
  exact (Config.config4012_lt X hI hC.1 hC.2 (P.noOverlap hIC.symm) hE₁ hE₁I hE₁C hE₂ hE₂I hE₂C hE
    (P.inside _) (P.radius_nonneg _) (P.inside _) (P.inside _)).le

end Four

end Malfatti
