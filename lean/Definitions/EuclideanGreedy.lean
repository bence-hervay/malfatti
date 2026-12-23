import Definitions.Euclidean

/-!
# Greedy packings in plain Euclidean geometry

The greedy algorithm fills a region with discs one after the other, each time with a largest disc that does not overlap
the earlier ones. There can be several largest discs, so `IsGreedy S c r` says that the discs with centres `c 0, c 1, …`
and radii `r 0, r 1, …` are *one* possible outcome. `GreedyIsOptimal n` is Melissen's conjecture for `n` discs, for every
outcome of the greedy algorithm.

As in `Definitions.Euclidean`, a disc is a closed ball of `EuclideanSpace ℝ (Fin 2)`, and discs do not overlap if the open
balls are disjoint.
-/

namespace Malfatti.Statement

open Real Metric

/-- The discs with centres `c k` and radii `r k` are placed in `S` greedily. -/
structure IsGreedy (S : Set Plane) (c : ℕ → Plane) (r : ℕ → ℝ) : Prop where
  /-- Every radius is non-negative. -/
  nonneg : ∀ k, 0 ≤ r k
  /-- Every disc lies in `S`. -/
  subset : ∀ k, closedBall (c k) (r k) ⊆ S
  /-- Every disc does not overlap the earlier ones. -/
  disjoint : ∀ k, ∀ j < k, Disjoint (ball (c k) (r k)) (ball (c j) (r j))
  /-- No disc in `S` that does not overlap the earlier ones is larger. -/
  largest : ∀ k (p : Plane) (s : ℝ), 0 ≤ s → closedBall p s ⊆ S →
    (∀ j < k, Disjoint (ball p s) (ball (c j) (r j))) → s ≤ r k

/-- **Melissen's conjecture for `n` discs.** If discs are placed greedily in a triangle `ABC`, the first `n` of them have
at least as much area as any `n` discs in the triangle that do not overlap. -/
def GreedyIsOptimal (n : ℕ) : Prop :=
  ∀ A B C : Plane, AffineIndependent ℝ ![A, B, C] →
    ∀ (c : ℕ → Plane) (r : ℕ → ℝ), IsGreedy (convexHull ℝ {A, B, C}) c r →
    ∀ (c' : Fin n → Plane) (r' : Fin n → ℝ), (∀ i, 0 ≤ r' i) →
      (∀ i, closedBall (c' i) (r' i) ⊆ convexHull ℝ {A, B, C}) →
      (Pairwise fun i j => Disjoint (ball (c' i) (r' i)) (ball (c' j) (r' j))) →
      ∑ i, π * r' i ^ 2 ≤ ∑ k ∈ Finset.range n, π * r k ^ 2

end Malfatti.Statement
