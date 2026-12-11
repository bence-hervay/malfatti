import Modules.Leaves.MalfattiTriple

/-! # Leaf `MalfattiGap4041`: contact type 4.041, from `Config.config4041_lt`. -/

namespace Malfatti

namespace Four

theorem malfattiGap4041 : Leaf.MalfattiGap4041 := by
  intro T P _ M d X hM hd hc ht hD hDX hDY
  rw [area_eq_of_distinct P (distinct_of_injective hM hd)]
  exact (Config.config4041_lt (malfattiTriple_of P hc ht) X hD hDX hDY (P.inside _)
    (P.radius_nonneg _)).le

end Four

end Malfatti
