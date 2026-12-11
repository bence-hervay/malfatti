import Modules.Leaves.Common
import Modules.Comparison.Config.Apex

/-! # Leaf `Apex4042`: contact type 4.042, from `Config.config4042_lt`. -/

namespace Malfatti

namespace Four

theorem apex4042 : Leaf.Apex4042 := by
  intro T P _ iA iB iC iD X hd hA hB hC hD hCA hCB hDA hDB hDC
  rw [area_eq_of_distinct P hd]
  obtain ⟨hAB, -, -, -, -, -⟩ := hd
  have e1 : X + 1 + 1 = X + 2 := (by decide : ∀ X : Fin 3, X + 1 + 1 = X + 2) X
  have e2 : X + 1 + 2 = X := (by decide : ∀ X : Fin 3, X + 1 + 2 = X) X
  have e3 : X + 2 + 1 = X := (by decide : ∀ X : Fin 3, X + 2 + 1 = X) X
  have e4 : X + 2 + 2 = X + 1 := (by decide : ∀ X : Fin 3, X + 2 + 2 = X + 1) X
  obtain ⟨hB₁, hB₂⟩ := hB
  obtain ⟨hC₁, hC₂⟩ := hC
  rw [e1] at hB₁
  rw [e2] at hB₂
  rw [e3] at hC₁
  rw [e4] at hC₂
  exact (Config.config4042_lt X hA.1 hA.2 hB₁ hB₂ hC₁ hC₂ hD hCA hCB hDA hDB hDC (P.noOverlap hAB)
    (P.inside _) (P.inside _) (P.inside _) (P.inside _) (P.radius_nonneg _) (P.radius_nonneg _)
    (P.radius_nonneg _) (P.radius_nonneg _)).le

end Four

end Malfatti
