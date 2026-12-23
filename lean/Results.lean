import Results.One
import Results.Two
import Results.Three
import Results.Four
import Results.Greedy

/-!
# Results: Melissen's conjecture for one to five discs

Melissen's conjecture says that, in every triangle, the greedy packing (repeatedly add the largest disc
that fits) maximises the total area of `n` non-overlapping discs. There are two proofs; they share only the first step
(an optimal packing exists and is rigid, `Modules.Rigidity`).

**The general method** (`Results.Greedy`, `Modules.General`) covers `n ≤ 5`, for every greedy sequence of discs
(`Definitions.EuclideanGreedy`): `Statement.greedyIsOptimal`.

**Case by case** for `n ≤ 4`: the theorems in the table bound the area by the best corner-chain packing
(`greedyArea`, `greedyValue`). For `n ≤ 4` this is the greedy packing (`Statement.greedy_area`). Each case is
stated in two forms, both defined in `Definitions`:

* `MelissenConjecture n` (`Definitions.Melissen`): the normal form, for triangles scaled to inradius `1`,
  in the parametrisation `t_X = tan ((π - X) / 4)`.
* `Statement.EuclideanMelissen n` (`Definitions.Euclidean`): only Mathlib notions. It covers any three
  affinely independent points of `EuclideanSpace ℝ (Fin 2)` and closed balls with disjoint interiors in
  their convex hull, bounded by `π ρ² · greedyValue t n`.

| n | normal form | Euclidean form | proof |
|---|---|---|---|
| 1 | `melissen_one` | `Statement.euclideanMelissen_one` | the incircle is the largest disc |
| 2 | `melissen_two` | `Statement.euclideanMelissen_two` | separation: `r₁ + r₂ ≤ 1 + max t²`, then convexity |
| 3 | `melissen_three` | `Statement.euclideanMelissen_three` | rigidity reduction, four contact patterns, Goldberg |
| 4 | `melissen_four` | `Statement.euclideanMelissen_four` | rigidity reduction, kernel-enumerated case tree, 20 leaves |

For `n = 4` the optimum is determined exactly: `Statement.isGreatest_four`. `Statement.volume_iUnion_le_four`
states the four-disc bound for Mathlib's Lebesgue measure of the region the discs cover.

Each theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`; the
`#print axioms` lines below show this whenever the file is compiled.
-/

#print axioms Malfatti.melissen_one
#print axioms Malfatti.melissen_two
#print axioms Malfatti.melissen_three
#print axioms Malfatti.melissen_four
#print axioms Malfatti.Statement.euclideanMelissen_one
#print axioms Malfatti.Statement.euclideanMelissen_two
#print axioms Malfatti.Statement.euclideanMelissen_three
#print axioms Malfatti.Statement.euclideanMelissen_four
#print axioms Malfatti.Statement.isGreatest_four
#print axioms Malfatti.Statement.volume_iUnion_le_four
#print axioms Malfatti.Statement.greedyIsOptimal
#print axioms Malfatti.Statement.greedy_area
#print axioms Malfatti.Statement.exists_isGreedy_triangle
