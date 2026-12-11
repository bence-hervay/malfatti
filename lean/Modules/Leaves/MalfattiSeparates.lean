import Modules.CaseTree.Leaves
import Modules.Kill.Separation

/-!
# Leaf `MalfattiSeparates`

Discs `M 0, M 1, M 2` of a rigid optimal 4-packing stand at the three corners and touch cyclically
(`M Y` touches `M (Y + 1)`), so they are the Malfatti circles. A fourth disc `w` touching side `X` does not
touch `M X`.

**Idea.** Write `A = M (X + 1)` and `B = M (X + 2)` for the discs at the two ends of side `X`, and
`C = M X` for the disc at the opposite corner. `A` and `B` touch each other and both touch side `X`. Read
off the position of `w` along side `X` (its touching point there):

* beyond `A`, towards vertex `X + 1`: then `w` lies in the *cell* of `A`, the region cut off by `A` and
  the two sides through vertex `X + 1` (`Kill.mem_cell_of_side`). The boundary of the cell is covered by
  `A` and those two sides, so a disc touching `w` and different from `A` stays in the cell
  (`Kill.Poly.mem_of_touches`), and no disc of that cell touches side `X + 1`
  (`Kill.not_touchesSide_of_mem_cell`). But `C` touches side `X + 1`;
* beyond `B`, towards vertex `X + 2`: the same argument with the cell of `B` and side `X + 2`;
* between `A` and `B`: then `w` stands strictly between two touching discs on side `X`, so it lies in
  their gap trapezoid, and every disc touching it touches no side other than `X` (`Kill.middle_kill`).
  But `C` touches sides `X + 1` and `X + 2`.

The general statement, for any packing with positive radii, is `Kill.malfatti_separates`
(`Modules/Kill/Separation.lean`); here it is specialised to the leaf. Only positive radii of the
rigid optimal packing are used (`Packing.RigidOptimal.r_pos`).
-/

namespace Malfatti

namespace Four

open Variational Triangle

/-- **The Malfatti circles separate.** In a rigid optimal 4-packing whose discs `M 0, M 1, M 2` are at the
three corners and touch cyclically, a fourth disc touching side `X` does not touch `M X`. -/
theorem malfattiSeparates : Leaf.MalfattiSeparates := by
  intro T P hP M w X hM hw hcorner hcyc hwX
  -- the three Malfatti labels are different
  have ne : ∀ {Y Z : Fin 3}, Y ≠ Z → M Y ≠ M Z := fun h e => h (hM e)
  have h10 : X + 1 ≠ X := by fin_cases X <;> decide
  have h20 : X + 2 ≠ X := by fin_cases X <;> decide
  -- the two discs at the ends of side `X` touch: `M (X + 1)` touches `M (X + 1 + 1) = M (X + 2)`
  have tab := hcyc (X + 1)
  rw [fin3_add_one_add_one] at tab
  exact Kill.malfatti_separates P hP.r_pos (ne h10) (ne h20) (hw _) (hw _) (hcorner (X + 1))
    (hcorner (X + 2)) (hcorner X) tab hwX

/-- The leaf `Leaf.MalfattiSeparates` holds (name used by the leaf manifest). -/
theorem Leaf.MalfattiSeparates_holds : Leaf.MalfattiSeparates := malfattiSeparates

end Four

end Malfatti
