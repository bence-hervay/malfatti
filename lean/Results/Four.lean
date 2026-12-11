import Results.Three
import Modules.CaseTree.Main
import Modules.Kill.Leaves
import Modules.Leaves.ChainIncircle
import Modules.Leaves.GapUnique
import Modules.Leaves.RowOfThree
import Modules.Leaves.MalfattiSeparates
import Modules.Leaves.Stacked4001
import Modules.Leaves.Stacked4002
import Modules.Leaves.Stacked4004
import Modules.Leaves.Stacked4005
import Modules.Leaves.Stacked4006
import Modules.Leaves.Stacked4007
import Modules.Leaves.Stacked4008
import Modules.Leaves.CornerMalfatti4012
import Modules.Leaves.MalfattiChain4040
import Modules.Leaves.MalfattiGap4041
import Modules.Leaves.MalfattiInterstice4043
import Modules.Leaves.Apex4042
import Modules.Euclidean.Volume

/-!
# Four discs

As far as we know, this case of the conjecture had not been proved before. The argument is the case
tree `Four.melissen_four_of_leaves` (`Modules.CaseTree.Main`):

1. given `melissen_three`, it suffices to bound the area of a *rigid optimal* packing of four discs
   (`melissen_four_of_rigidOptimal`, `Modules.Three.Side`);
2. its contact pattern, after sorting the labels, passes the rigidity counts, and a kernel enumeration
   (`Four.classify`, `Modules.CaseTree.Classify`) assigns to every such pattern one of twenty leaves,
   either a *kill* (the pattern is geometrically impossible) or a *compare* (the area is below the
   greedy value);
3. each leaf is a theorem:

| leaf | proof | file |
|---|---|---|
| `Interstice` | `Kill.leaf_interstice` | `Modules/Kill/Leaves.lean` |
| `ConeSeparation` | `Kill.leaf_coneSeparation` | `Modules/Kill/Leaves.lean` |
| `CellClosed` | `Kill.leaf_cellClosed` | `Modules/Kill/Leaves.lean` |
| `RowOfThree` | `Four.rowOfThree` | `Modules/Leaves/RowOfThree.lean` |
| `MalfattiSeparates` | `Four.malfattiSeparates` | `Modules/Leaves/MalfattiSeparates.lean` |
| `GapUnique` | `Four.gapUnique` | `Modules/Leaves/GapUnique.lean` |
| `CornerCycle` | `Kill.leaf_cornerCycle` | `Modules/Kill/Leaves.lean` |
| `ChainIncircle` | `Four.chainIncircle` | `Modules/Leaves/ChainIncircle.lean` |
| `Stacked4001` … `Apex4042` (12 configuration leaves) | `Four.stacked4001` … `Four.apex4042` | `Modules/Leaves/*.lean` |

The configuration leaves compare a rigid arrangement of four discs with the greedy value, by
polynomial certificates checked in the kernel (`Modules.Comparison`).

With `Statement.exists_greedy_euclidean` (the best chain packing realises the bound in every triangle),
the Euclidean form determines the optimum exactly: `Statement.isGreatest_four`. With Mathlib's Lebesgue
measure in place of `π r²`, the bound is `Statement.volume_iUnion_le_four`.
-/

namespace Malfatti

/-- **Melissen's conjecture for four discs.** In every triangle, the total area of four
non-overlapping discs is at most the area of the best corner-chain packing (the greedy packing, see
`Definitions.Greedy`). -/
theorem melissen_four : MelissenConjecture 4 :=
  Four.melissen_four_of_leaves melissen_three
    Kill.leaf_interstice Kill.leaf_coneSeparation Kill.leaf_cellClosed
    Four.rowOfThree Four.malfattiSeparates Four.gapUnique Kill.leaf_cornerCycle
    Four.chainIncircle
    Four.stacked4001 Four.stacked4005 Four.stacked4006 Four.stacked4007 Four.stacked4004
    Four.stacked4002 Four.stacked4008
    Four.cornerMalfatti4012 Four.malfattiChain4040 Four.malfattiGap4041
    Four.malfattiInterstice4043 Four.apex4042

end Malfatti

namespace Malfatti.Statement

/-- **Melissen's conjecture for four discs, Euclidean form.** Four closed discs with disjoint interiors
in a triangle `ABC` of inradius `ρ` have total area at most `π ρ² · greedyValue t 4`, the area of the
best corner-chain packing (the greedy packing, see `Definitions.Greedy`): `π ρ² (1 + s)`, where `s` is
the sum of the three largest numbers among `t_X ^ 4, t_X ^ 8, t_X ^ 12` (`X` an angle of the triangle,
`t_X = tan ((π - X) / 4)`). -/
theorem euclideanMelissen_four : EuclideanMelissen 4 :=
  (euclideanMelissen_iff 4).2 melissen_four

open EuclideanGeometry Real in
/-- **The optimal packing of four discs in a triangle.** Among all ways to place four closed discs with
disjoint interiors in the triangle `ABC`, the largest total area is `π ρ² · greedyValue t 4`, the area
of the best corner-chain packing (the greedy packing, see `Definitions.Greedy`): that packing attains it
(`exists_greedy_euclidean`), and no four discs exceed it (`euclideanMelissen_four`). -/
theorem isGreatest_four (A B C : Plane) (hABC : AffineIndependent ℝ ![A, B, C]) :
    IsGreatest
      {a : ℝ | ∃ (c : Fin 4 → Plane) (r : Fin 4 → ℝ), (∀ i, 0 ≤ r i) ∧
        (∀ i, Metric.closedBall (c i) (r i) ⊆ convexHull ℝ {A, B, C}) ∧
        (Pairwise fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) ∧
        a = ∑ i, π * r i ^ 2}
      (π * (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Plane).inradius ^ 2 *
        greedyValue ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] 4) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, r, hr, hsub, hdisj, harea⟩ := exists_greedy_euclidean A B C hABC 4
    exact ⟨c, r, hr, hsub, hdisj, harea.symm⟩
  · rintro a ⟨c, r, hr, hsub, hdisj, rfl⟩
    exact euclideanMelissen_four A B C hABC c r hr hsub hdisj

open EuclideanGeometry Real MeasureTheory in
/-- **The area covered by four discs.** Four closed discs with disjoint interiors in a triangle `ABC` of
inradius `ρ` cover a region whose Lebesgue measure is at most `π ρ² · greedyValue t 4`. This is
`euclideanMelissen_four` with Mathlib's measure in place of `π r²`
(`volume_iUnion_le_of_euclideanMelissen`). -/
theorem volume_iUnion_le_four (A B C : Plane) (hABC : AffineIndependent ℝ ![A, B, C])
    (c : Fin 4 → Plane) (r : Fin 4 → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hin : ∀ i, Metric.closedBall (c i) (r i) ⊆ convexHull ℝ {A, B, C})
    (hdisj : Pairwise fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) :
    volume (⋃ i, Metric.closedBall (c i) (r i)) ≤
      ENNReal.ofReal (π * (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Plane).inradius ^ 2 *
        greedyValue ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] 4) :=
  volume_iUnion_le_of_euclideanMelissen euclideanMelissen_four A B C hABC c r hr hin hdisj

end Malfatti.Statement
