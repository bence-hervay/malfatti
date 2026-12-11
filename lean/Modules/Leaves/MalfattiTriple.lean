import Modules.Leaves.Common
import Modules.Comparison.Config.MalfattiPlus

/-! # The Malfatti discs of a packing as a `Config.MalfattiTriple` -/

namespace Malfatti

namespace Four

open Variational

/-- The Malfatti discs of a packing, as a `Config.MalfattiTriple`. -/
lemma malfattiTriple_of {T : Triangle} (P : Packing T 4) {M : Fin 3 → Fin 4}
    (hc : ∀ Y, AtCorner T (P.disc (M Y)) Y) (ht : ∀ Y, Touches (P.disc (M Y)) (P.disc (M (Y + 1)))) :
    Config.MalfattiTriple T fun Y => P.disc (M Y) :=
  ⟨hc, ht, fun _ => P.inside _, fun _ => P.radius_nonneg _⟩

end Four

end Malfatti
