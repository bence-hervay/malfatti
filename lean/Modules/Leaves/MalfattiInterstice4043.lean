import Modules.Leaves.MalfattiTriple

/-! # Leaf `MalfattiInterstice4043`: contact type 4.043, from `Config.config4043_lt`. -/

namespace Malfatti

namespace Four

theorem malfattiInterstice4043 : Leaf.MalfattiInterstice4043 := by
  intro T P _ M d hM hd hc ht hD
  rw [area_eq_of_distinct P (distinct_of_injective hM hd)]
  exact (Config.config4043_lt (malfattiTriple_of P hc ht) (hD 0) (hD 1) (hD 2)
    (P.radius_nonneg _)).le

end Four

end Malfatti
