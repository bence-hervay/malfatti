import Modules.Euclidean.Bridge
import Modules.Euclidean.Realize

/-!
# The two statements are equivalent, and the greedy value is attained

* `melissenConjecture_of_euclideanMelissen`: the Euclidean statement implies the normal form.
  Every shape `T` is the shape of a Euclidean triangle (`exists_triangle_of_shape`), and every disc
  of the normalised triangle comes from a disc of that triangle (`exists_normalForm`).
* `euclideanMelissen_iff`: hence `EuclideanMelissen n ↔ MelissenConjecture n`.
* `exists_greedy_euclidean`: in every triangle `ABC` there are `n` discs with disjoint interiors of
  total area exactly `π ρ² · greedyValue t n` (the chain packing `greedyPacking`, carried back to
  `ABC`). So the bound in `EuclideanMelissen n` cannot be lowered, and for `n ≤ 4`, where `Results`
  proves `EuclideanMelissen n`, the maximum total area is exactly `π ρ² · greedyValue t n`. A wrong
  (too large) greedy formula would make `exists_greedy_euclidean` false.
-/

namespace Malfatti.Statement

open EuclideanGeometry Real

lemma Triangle.ext_t {T T' : Triangle} (h : T.t = T'.t) : T = T' := by
  cases T; cases T'; cases h; rfl

/-- Carry a packing of the normalised triangle back to a Euclidean triangle: discs of radius
`ρ r` at preimage centres, inside `ABC` and with disjoint interiors. -/
lemma pullback_packing {A B C : Plane} {T : Triangle} {ρ : ℝ} {f : Plane → ℝ × ℝ} (hρ : 0 < ρ)
    (hiso : ∀ p q, ρ ^ 2 * (((f p).1 - (f q).1) ^ 2 + ((f p).2 - (f q).2) ^ 2) = dist p q ^ 2)
    (hinv : ∀ x y r', 0 ≤ r' → (⟨x, y, r'⟩ : Disc).Inside T →
        ∃ c, f c = (x, y) ∧ Metric.closedBall c (ρ * r') ⊆ convexHull ℝ {A, B, C})
    {n : ℕ} (P : Packing T n) :
    ∃ c : Fin n → Plane,
      (∀ i, 0 ≤ ρ * (P.disc i).r) ∧
      (∀ i, Metric.closedBall (c i) (ρ * (P.disc i).r) ⊆ convexHull ℝ {A, B, C}) ∧
      (Pairwise fun i j =>
        Disjoint (Metric.ball (c i) (ρ * (P.disc i).r)) (Metric.ball (c j) (ρ * (P.disc j).r))) := by
  choose c hfc hsub using fun i =>
    hinv (P.disc i).x (P.disc i).y (P.disc i).r (P.radius_nonneg i) (P.inside i)
  refine ⟨c, fun i => mul_nonneg hρ.le (P.radius_nonneg i), hsub, ?_⟩
  intro i j hij
  apply Metric.ball_disjoint_ball
  have h := P.noOverlap hij
  have hd := hiso (c i) (c j)
  rw [hfc i, hfc j] at hd
  simp only [Disc.NoOverlap] at h
  have hsq : (ρ * (P.disc i).r + ρ * (P.disc j).r) ^ 2 ≤ dist (c i) (c j) ^ 2 := by
    rw [← hd, ← mul_add, mul_pow]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h0 : 0 ≤ ρ * (P.disc i).r + ρ * (P.disc j).r :=
    add_nonneg (mul_nonneg hρ.le (P.radius_nonneg i)) (mul_nonneg hρ.le (P.radius_nonneg j))
  exact (sq_le_sq₀ h0 dist_nonneg).1 hsq

lemma sum_area_pullback {T : Triangle} {n : ℕ} (P : Packing T n) (ρ : ℝ) :
    ∑ i, π * (ρ * (P.disc i).r) ^ 2 = π * ρ ^ 2 * P.area := by
  simp only [Packing.area, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The Euclidean statement implies the normal form.** -/
theorem melissenConjecture_of_euclideanMelissen {n : ℕ} (h : EuclideanMelissen n) :
    MelissenConjecture n := by
  intro T P
  obtain ⟨A, B, C, hABC, hshape⟩ := exists_triangle_of_shape T
  obtain ⟨T', ρ, f, hρ, hinr, hT', hiso, -, hinv⟩ := exists_normalForm A B C hABC
  obtain rfl : T' = T := Triangle.ext_t (hT'.trans hshape)
  obtain ⟨c, hr, hsub, hdisj⟩ := pullback_packing hρ hiso hinv P
  have key : ∑ i, π * (ρ * (P.disc i).r) ^ 2 ≤
      π * (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Plane).inradius ^ 2 *
        greedyValue ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] n :=
    h A B C hABC c _ hr hsub hdisj
  rw [hinr, hshape, greedyValue_eq, sum_area_pullback] at key
  have hpos : 0 < π * ρ ^ 2 := by positivity
  exact le_of_mul_le_mul_left key hpos

/-- **The trusted Euclidean statement is equivalent to the normal form.** -/
theorem euclideanMelissen_iff (n : ℕ) : EuclideanMelissen n ↔ MelissenConjecture n :=
  ⟨melissenConjecture_of_euclideanMelissen, euclideanMelissen_of_melissenConjecture⟩

/-- **The greedy value is attained in every triangle**: there are `n` closed discs with disjoint
interiors in `ABC` whose total area is exactly `π ρ² · greedyValue t n`. -/
theorem exists_greedy_euclidean (A B C : Plane) (hABC : AffineIndependent ℝ ![A, B, C]) (n : ℕ) :
    ∃ (c : Fin n → Plane) (r : Fin n → ℝ),
      (∀ i, 0 ≤ r i) ∧
      (∀ i, Metric.closedBall (c i) (r i) ⊆ convexHull ℝ {A, B, C}) ∧
      (Pairwise fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) ∧
      ∑ i, π * r i ^ 2 =
        π * (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Plane).inradius ^ 2 *
          greedyValue ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] n := by
  obtain ⟨T, ρ, f, hρ, hinr, hT, hiso, -, hinv⟩ := exists_normalForm A B C hABC
  obtain ⟨c, hr, hsub, hdisj⟩ := pullback_packing hρ hiso hinv (greedyPacking T n)
  refine ⟨c, _, hr, hsub, hdisj, ?_⟩
  show ∑ i, π * (ρ * ((greedyPacking T n).disc i).r) ^ 2 = _
  rw [hinr, ← hT, greedyValue_eq, sum_area_pullback, greedyPacking_area]

end Malfatti.Statement
