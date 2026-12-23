import Definitions.Disc

/-!
# Greedy sequences of discs

The greedy algorithm places discs in the triangle one after the other, each time a largest disc that does
not overlap the earlier ones. There can be several largest discs, so a greedy sequence is not unique;
`GreedySeq T D` says that `D 0, D 1, D 2, …` is one of them.
-/

namespace Malfatti

/-- `D 0, D 1, …` is a greedy sequence in `T`: every `D k` is a disc in the triangle that does not overlap
the earlier ones, and no such disc has a larger radius. -/
structure GreedySeq (T : Triangle) (D : ℕ → Disc) : Prop where
  /-- Every radius is non-negative. -/
  radius_nonneg : ∀ k, 0 ≤ (D k).r
  /-- Every disc lies in the triangle. -/
  inside : ∀ k, (D k).Inside T
  /-- Every disc does not overlap the earlier ones. -/
  noOverlap : ∀ k, ∀ j < k, (D k).NoOverlap (D j)
  /-- A disc in the triangle that does not overlap `D 0, …, D (k - 1)` is at most as large as `D k`. -/
  largest : ∀ k, ∀ E : Disc, 0 ≤ E.r → E.Inside T → (∀ j < k, E.NoOverlap (D j)) → E.r ≤ (D k).r

end Malfatti
