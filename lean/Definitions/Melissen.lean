import Definitions.Disc
import Definitions.Greedy

/-!
# Melissen's conjecture, normal form

**Melissen's conjecture (1997).** In every triangle, the greedy packing of `n` discs has the largest
total area among all packings of `n` discs.

It is stated here with `greedyArea T n`, the area of the best chain packing with `n - 1` corner discs
(`Definitions.Greedy`). For `n ≤ 4` this is the area of the greedy packing (`Statement.greedy_area` in
`Results.Greedy`); `Definitions.EuclideanGreedy` has the statement for all `n`. The triangle is normalised to inradius `1` and described by its tan-quarter coordinates (`Definitions.Triangle`);
`Definitions.Euclidean` states the same in plain Euclidean geometry, and `Modules.Euclidean.Converse`
proves the two forms equivalent.
-/

namespace Malfatti

/-- **Melissen's conjecture** for `n` discs (`n ≤ 4`): no packing of `n` discs in a triangle has larger
total area than the best chain packing, which for `n ≤ 4` is the greedy packing. -/
def MelissenConjecture (n : ℕ) : Prop :=
  ∀ (T : Triangle) (P : Packing T n), P.area ≤ greedyArea T n

end Malfatti
