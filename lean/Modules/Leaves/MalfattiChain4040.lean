import Modules.Leaves.MalfattiTriple

/-! # Leaf `MalfattiChain4040`: contact type 4.040, from `Config.config4040_lt`. -/

namespace Malfatti

namespace Four

theorem malfattiChain4040 : Leaf.MalfattiChain4040 := by
  intro T P _ M d X hM hd hc ht hD hDM
  rw [area_eq_of_distinct P (distinct_of_injective hM hd)]
  exact (Config.config4040_lt (malfattiTriple_of P hc ht) X hD.1 hD.2 hDM
    (P.noOverlap (hd (X + 1))) (P.inside _) (P.radius_nonneg _)).le

end Four

end Malfatti
