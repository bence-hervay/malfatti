import Definitions.Triangle
import Definitions.Disc
import Definitions.Greedy
import Definitions.Melissen
import Definitions.Euclidean
import Definitions.EuclideanGreedy

/-!
# Definitions

Everything a reader has to trust besides Mathlib: the definitions used in the statements of `Results`.
These files import only Mathlib and each other. The only proof in them is the one-line check, in
`Allocation.allInFirst`, that putting all corner discs into corner `0` is an allocation.

* `Definitions.Triangle`: `Triangle` (a triangle shape in tan-quarter coordinates `t_X = tan ((π - X) / 4)`),
  `cos4`, `sin4`, `dot` and the side normals `Triangle.normal` of the triangle with unit incircle.
* `Definitions.Disc`: `Disc`, `Disc.NoOverlap`, `Disc.Inside`, `Packing T n` and `Packing.area`.
* `Definitions.Greedy`: `chainArea`, `Allocation` and `greedyArea`, the area of the best chain packing
  (for `n ≤ 4` the greedy packing, `Statement.greedy_area` in `Results.Greedy`).
* `Definitions.Melissen`: `MelissenConjecture n`, the normal form of the statement.
* `Definitions.Euclidean`: `Statement.EuclideanMelissen n`, the same statement for closed balls in the
  convex hull of three affinely independent points of `EuclideanSpace ℝ (Fin 2)`, with Mathlib's angles
  and inradius, and `Statement.greedyValue`, `Statement.chainValue`, `Statement.tanQuarter`.
* `Definitions.EuclideanGreedy`: `Statement.IsGreedy`, discs placed greedily (each one a largest disc that does not
  overlap the earlier ones), and `Statement.GreedyIsOptimal n`.
-/
