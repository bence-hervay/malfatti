import Results.Four
import Modules.General.Main
import Modules.General.Certs.N1.All
import Modules.General.Certs.N2.All
import Modules.General.Certs.N3.All
import Modules.General.Certs.N4.All
import Modules.General.Certs.N5.All

/-!
# Greedy is optimal for up to five discs

The general method (`Modules.General`): for each number `n` of discs the kernel lists all triangulations with `n` inner
nodes, and checks a certificate for each of them that is not stacked (`Modules/General/Certs/`).

There are 1, 3, 13, 68, 399 triangulations for `n = 1, …, 5` (OEIS A000260), and 0, 0, 1, 13, 126 of them are not
stacked.

For at most four discs this also shows that the greedy packing has the area `greedyValue` of the best corner-chain packing
(`Statement.greedy_area`), which the statements in the other files of `Results` use.
-/

namespace Malfatti

/-- All discs of an optimal packing of at most five discs are discs of the Apollonian gasket of the triangle. -/
theorem optimalInGasket {n : ℕ} (hn : n ≤ 5) : OptimalInGasket n := by
  interval_cases n
  exacts [optimalInGasket_zero, Cert.optimalInGasket1, Cert.optimalInGasket2, Cert.optimalInGasket3,
    Cert.optimalInGasket4, Cert.optimalInGasket5]

/-- **Greedy is optimal for up to five discs.** If discs are placed greedily in a triangle, the first `n ≤ 5` of them have
at least as much area as any `n` discs in the triangle that do not overlap. -/
theorem Statement.greedyIsOptimal {n : ℕ} (hn : n ≤ 5) : GreedyIsOptimal n :=
  greedyIsOptimal_of_gasket (fun _ hm => optimalInGasket hm) hn

namespace Statement

open EuclideanGeometry Real

/-- **The area of greedy packings of up to four discs**: it is the area of the best corner-chain packing. -/
theorem greedy_area {n : ℕ} (hn : n ≤ 4) {A B C : Plane} (hABC : AffineIndependent ℝ ![A, B, C]) {c : ℕ → Plane}
    {r : ℕ → ℝ} (h : IsGreedy (convexHull ℝ {A, B, C}) c r) :
    ∑ k ∈ Finset.range n, π * r k ^ 2 = π * (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Plane).inradius ^ 2 *
      greedyValue ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] n := by
  have hM : EuclideanMelissen n := by
    interval_cases n
    exacts [euclideanMelissen_of_melissenConjecture fun T P => by simp [Packing.area, greedyArea],
      euclideanMelissen_one, euclideanMelissen_two, euclideanMelissen_three, euclideanMelissen_four]
  apply le_antisymm
  · rw [← Fin.sum_univ_eq_sum_range (fun k => π * r k ^ 2) n]
    refine hM A B C hABC (fun i => c i) (fun i => r i) (fun i => h.nonneg i) (fun i => h.subset i) fun i j hij => ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
    · exact (h.disjoint j i h1).symm
    · exact h.disjoint i j h1
  · obtain ⟨c', r', hr, hsub, hdis, harea⟩ := exists_greedy_euclidean A B C hABC n
    rw [← harea]
    exact greedyIsOptimal (by omega) A B C hABC c r h c' r' hr hsub hdis

end Statement

end Malfatti
