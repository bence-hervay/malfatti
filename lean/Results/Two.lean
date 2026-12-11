import Results.One
import Modules.Two.TwoDiscs

/-!
# Two discs (Andreatta–Bezdek–Boroński 2011)

Two non-overlapping discs in a triangle have total area at most that of the incircle plus the largest
corner disc, `1 + max_k t_k⁴` in the normal form. The proof (`Modules.Two.TwoDiscs`) goes through the
linear bound `r₁ + r₂ ≤ 1 + max_k t_k²` (`Separation.radius_sum_le`): the line perpendicular to the
segment between the centres separates the discs, and the containment inequalities of the two discs,
weighted along that direction, add up to it. Then `r₁² + r₂²` is convex, so on the polygon
`0 ≤ rᵢ ≤ 1`, `r₁ + r₂ ≤ 1 + s` it is largest at a vertex (`Separation.sq_add_sq_le`).
-/

namespace Malfatti

open Separation in
/-- **Melissen's conjecture for two discs** (Andreatta–Bezdek–Boroński 2011): no two non-overlapping
discs in a triangle have more total area than the incircle and the largest corner disc. -/
theorem melissen_two : MelissenConjecture 2 := by
  intro T P
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ T.t Finset.univ_nonempty
  have hk' : ∀ j, T.t j ≤ T.t k := fun j => hk j (Finset.mem_univ j)
  have hσ := radius_sum_le (P.inside 0) (P.inside 1) (P.noOverlap (show (0 : Fin 2) ≠ 1 by decide))
    (P.radius_nonneg 0) (P.radius_nonneg 1) k hk'
  have hsq := sq_add_sq_le (P.radius_nonneg 0) (Disc.radius_le_one (P.inside 0))
    (P.radius_nonneg 1) (Disc.radius_le_one (P.inside 1)) (sq_nonneg (T.t k)) hσ
  calc P.area = (P.disc 0).r ^ 2 + (P.disc 1).r ^ 2 := by simp [Packing.area, Fin.sum_univ_two]
    _ ≤ 1 + (T.t k ^ 2) ^ 2 := hsq
    _ = 1 + T.t k ^ 4 := by ring
    _ ≤ greedyArea T 2 := one_add_pow_four_le_greedyArea T k

end Malfatti

namespace Malfatti.Statement

/-- **Melissen's conjecture for two discs, Euclidean form**: two closed discs with disjoint interiors
in a triangle of inradius `ρ` have total area at most `π ρ² · greedyValue t 2 = π ρ² (1 + max_X t_X⁴)`,
the incircle plus the largest corner disc. -/
theorem euclideanMelissen_two : EuclideanMelissen 2 :=
  euclideanMelissen_of_melissenConjecture melissen_two

end Malfatti.Statement
