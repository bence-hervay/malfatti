import Modules.CaseTree.Leaves
import Modules.Kill.Interstice
import Modules.Kill.Incircle
import Modules.Kill.Cell
import Modules.Kill.Corner
import Modules.Kill.Separation

/-!
# The kill leaves of the `n = 4` case tree

Proofs of the kill leaves stated in `Modules.CaseTree.Leaves` from the general kill lemmas of
`Modules.Kill`:

| leaf | proof |
|---|---|
| `Four.Leaf.Interstice` | `Kill.interstice` |
| `Four.Leaf.ConeSeparation` | `Triangle.not_touches_of_cone_ne` (strict cone lemma) |
| `Four.Leaf.CellClosed` | `Kill.cell_closed_of_two` (cell of the outer disc, separation engine) |
| `Four.Leaf.CornerCycle` | `Kill.corner_cycle` |
| `Four.Leaf.RowOfThree` | `Kill.row_of_three` (gap trapezoid of the outer two) |
| `Four.Leaf.MalfattiSeparates` | `Kill.malfatti_separates` (two cells and a gap trapezoid) |
| `Four.Leaf.GapUnique` | `Kill.gap_unique` (Ford relations on the side) |

`Kill.allKillLeaves` bundles the seven.
-/

namespace Malfatti

namespace Kill

open Variational Triangle Four

/-- **INTERSTICE leaf.** -/
theorem leaf_interstice : Leaf.Interstice := by
  intro T P hP h
  have t : ∀ i j : Fin 4, i ≠ j → Touches (P.disc i) (P.disc j) := h
  rcases interstice (hP.r_pos 0) (hP.r_pos 1) (hP.r_pos 2) (hP.r_pos 3) (t 0 1 (by decide))
    (t 0 2 (by decide)) (t 0 3 (by decide)) (t 1 2 (by decide)) (t 1 3 (by decide))
    (t 2 3 (by decide)) (P.inside 0) (P.inside 1) (P.inside 2) (P.inside 3) with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

/-- **Cone separation leaf (lemma 4(c), `Modules.Kill.Incircle`).** -/
theorem leaf_coneSeparation : Leaf.ConeSeparation := by
  intro T P hP i₀ j l X Y hI hj hl _ hXY hcj hcl
  have nj : (P.disc j).NoOverlap incircle := by
    have h : (P.disc j).NoOverlap (P.disc i₀) := P.noOverlap hj
    rwa [hI] at h
  have nl : (P.disc l).NoOverlap incircle := by
    have h : (P.disc l).NoOverlap (P.disc i₀) := P.noOverlap hl
    rwa [hI] at h
  exact T.not_touches_of_cone_ne hXY (P.inside j) (P.inside l) (hP.r_pos j) (hP.r_pos l) nj nl
    hcj.1 hcj.2 hcl.1 hcl.2

/-- **CELL leaf.** -/
theorem leaf_cellClosed : Leaf.CellClosed := by
  intro T P hP X a b hab ha _ hb _
  obtain ⟨i, o, hio, -, hcell⟩ := cell_closed_of_two P hP.r_pos hab ha.1 ha.2 hb.1 hb.2
  refine ⟨i, o, hio, fun w hw => ?_⟩
  exact hcell (R := TouchAvoid P o) (fun u v h => ⟨h.1, h.2.1, h.2.2.2⟩) w hw.to_reflTransGen

/-- **No 4-cycle at a corner leaf.** -/
theorem leaf_cornerCycle : Leaf.CornerCycle := by
  intro T P hP X a b c d hac hbd ha hb hc hd hab hbc hcd hda
  exact corner_cycle P hP.r_pos X hac hbd ha hb hc hd hab hbc hcd hda

/-- **Row of three leaf.** -/
theorem leaf_rowOfThree : Leaf.RowOfThree := by
  intro T P hP p q w v k hd tpq tpw tqw sp sq sw
  obtain ⟨hpq, hpw, hpv, hqw, hqv, hwv⟩ := hd
  exact row_of_three P hP.r_pos hpq hpw hpv hqw hqv hwv tpq tpw tqw sp sq sw

/-- **The Malfatti circles separate leaf.** -/
theorem leaf_malfattiSeparates : Leaf.MalfattiSeparates := by
  intro T P hP M w X hM hw hc hcyc hwX
  have ne : ∀ {Y Z : Fin 3}, Y ≠ Z → M Y ≠ M Z := fun h e => h (hM e)
  have h10 : X + 1 ≠ X := by fin_cases X <;> decide
  have h20 : X + 2 ≠ X := by fin_cases X <;> decide
  have tab := hcyc (X + 1)
  rw [fin3_add_one_add_one] at tab
  exact malfatti_separates P hP.r_pos (ne h10) (ne h20) (hw _) (hw _) (hc (X + 1))
    (hc (X + 2)) (hc X) tab hwX

/-- **The gap disc is unique leaf.** -/
theorem leaf_gapUnique : Leaf.GapUnique := by
  intro T P hP iI iP u w X k huw hk hI hPc tPI hu tuI tuP hw twI twP
  exact gap_unique P hP.r_pos huw hk hI hPc tPI hu tuI tuP hw twI twP

/-- All seven kill leaves of the `n = 4` case tree. -/
theorem allKillLeaves : Leaf.Interstice ∧ Leaf.ConeSeparation ∧ Leaf.CellClosed ∧ Leaf.RowOfThree ∧
    Leaf.MalfattiSeparates ∧ Leaf.GapUnique ∧ Leaf.CornerCycle :=
  ⟨leaf_interstice, leaf_coneSeparation, leaf_cellClosed, leaf_rowOfThree, leaf_malfattiSeparates,
    leaf_gapUnique, leaf_cornerCycle⟩

end Kill

end Malfatti
