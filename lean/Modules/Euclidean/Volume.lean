import Definitions.Euclidean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The statement with Lebesgue measure

`EuclideanMelissen` measures a disc of radius `r` by the number `π r²`. Here the same bound is stated for
Mathlib's Lebesgue measure of the region the discs cover, `volume (⋃ i, closedBall (c i) (r i))`. It
follows from `EuclideanMelissen n`: the measure of a union is at most the sum of the measures, and Mathlib
computes `volume (closedBall c r) = r² π` in the plane (`EuclideanSpace.volume_closedBall_fin_two`). So the
`π r²` of the statement is the area of the disc in Mathlib's sense.
-/

namespace Malfatti.Statement

open EuclideanGeometry Real MeasureTheory

/-- The area of a closed disc in the plane is `π r²`. -/
lemma volume_closedBall_eq (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (π * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul
    (by positivity), mul_comm]

/-- **Melissen's bound for the covered area.** If `EuclideanMelissen n` holds, then `n` closed discs
with disjoint interiors in a triangle cover a region of Lebesgue measure at most
`π ρ² · greedyValue t n`. -/
theorem volume_iUnion_le_of_euclideanMelissen {n : ℕ} (h : EuclideanMelissen n)
    (A B C : Plane) (hABC : AffineIndependent ℝ ![A, B, C]) (c : Fin n → Plane) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hin : ∀ i, Metric.closedBall (c i) (r i) ⊆ convexHull ℝ {A, B, C})
    (hdisj : Pairwise fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) :
    volume (⋃ i, Metric.closedBall (c i) (r i)) ≤
      ENNReal.ofReal (π * (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Plane).inradius ^ 2 *
        greedyValue ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] n) := by
  calc volume (⋃ i, Metric.closedBall (c i) (r i))
      ≤ ∑ i, volume (Metric.closedBall (c i) (r i)) := measure_iUnion_fintype_le _ _
    _ = ∑ i, ENNReal.ofReal (π * r i ^ 2) :=
        Finset.sum_congr rfl fun i _ => volume_closedBall_eq (c i) (hr i)
    _ = ENNReal.ofReal (∑ i, π * r i ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (h A B C hABC c r hr hin hdisj)

end Malfatti.Statement
