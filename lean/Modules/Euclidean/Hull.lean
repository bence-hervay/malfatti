import Modules.Euclidean.Plane

/-!
# Discs inside a triangle, the converse direction

`Modules.Euclidean.Plane` shows that a closed disc inside the solid triangle `ABC` keeps its radius
away from each side line. Here is the converse: if a closed disc keeps its radius away from all
three side lines (on the inner side), it lies in `convexHull ℝ {A, B, C}`.

The proof uses barycentric coordinates `λ_A(q) = (C - B) × (q - B) / D` (and cyclically), with
`D = (B - A) × (C - A)`: they add up to `1`, they reproduce `q`, and they are non-negative exactly
when `q` is on the inner side of the three side lines.
-/

namespace Malfatti.Statement

open EuclideanGeometry Real

/-- A point on the inner side of all three side lines lies in the solid triangle. -/
lemma mem_convexHull_of_sides {A B C q : Plane} (hD : cross (B - A) (C - A) ≠ 0)
    (h0 : 0 ≤ cross (B - A) (C - A) * cross (C - B) (q - B))
    (h1 : 0 ≤ cross (B - A) (C - A) * cross (A - C) (q - C))
    (h2 : 0 ≤ cross (B - A) (C - A) * cross (B - A) (q - A)) :
    q ∈ convexHull ℝ {A, B, C} := by
  set D := cross (B - A) (C - A) with hDdef
  have hD2 : 0 < D ^ 2 := by positivity
  -- barycentric coordinates
  let w : Fin 3 → ℝ := ![cross (C - B) (q - B) / D, cross (A - C) (q - C) / D,
    cross (B - A) (q - A) / D]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    have key : ∀ x : ℝ, 0 ≤ D * x → 0 ≤ x / D := fun x hx => by
      rw [show x / D = D * x / D ^ 2 by field_simp]
      positivity
    fin_cases i
    · exact key _ h0
    · exact key _ h1
    · exact key _ h2
  have hsum : ∑ i, w i = 1 := by
    simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hD, hDdef]
    simp only [cross, PiLp.sub_apply]
    ring
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ![A, B, C] i ∈ convexHull ℝ {A, B, C} := by
    intro i _
    apply subset_convexHull
    fin_cases i <;> simp
  have hmem := (convex_convexHull ℝ ({A, B, C} : Set Plane)).sum_mem hw hsum hz
  have key : ∀ x y z : ℝ, D * q 0 = x → D * q 1 = y → q 0 = x / D ∧ q 1 = y / D := by
    intro x y z hx hy
    exact ⟨by rw [← hx]; field_simp, by rw [← hy]; field_simp⟩
  have e0 : D * q 0 = cross (C - B) (q - B) * A 0 + cross (A - C) (q - C) * B 0
      + cross (B - A) (q - A) * C 0 := by
    rw [hDdef]; simp only [cross, PiLp.sub_apply]; ring
  have e1 : D * q 1 = cross (C - B) (q - B) * A 1 + cross (A - C) (q - C) * B 1
      + cross (B - A) (q - A) * C 1 := by
    rw [hDdef]; simp only [cross, PiLp.sub_apply]; ring
  obtain ⟨k0, k1⟩ := key _ _ 0 e0 e1
  convert hmem using 1
  ext j
  simp only [w, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  fin_cases j
  · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, k0]; ring
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, k1]; ring

/-- If a disc keeps distance `R` from the line `QR` (in the form of `radius_le_of_subset`), every
point of the disc is on the inner side of that line. -/
lemma side_nonneg_of_mem {P Q R c q : Plane} {ρ : ℝ}
    (hside : ρ * ‖R - Q‖ * |cross (Q - P) (R - P)| ≤ cross (Q - P) (R - P) * cross (R - Q) (c - Q))
    (hq : dist q c ≤ ρ) : 0 ≤ cross (Q - P) (R - P) * cross (R - Q) (q - Q) := by
  set D := cross (Q - P) (R - P)
  set κ := cross (R - Q) (q - c)
  have hsplit : cross (R - Q) (q - Q) = cross (R - Q) (c - Q) + κ := by
    simp only [κ, cross, PiLp.sub_apply]; ring
  -- `|κ| ≤ ‖R - Q‖ · |q - c|` (Lagrange's identity in the plane)
  have hκ : |κ| ≤ ‖R - Q‖ * dist q c := by
    have hl := norm_sub_sq R Q
    have hd := dist_sq_eq q c
    have lag : κ ^ 2 ≤ (‖R - Q‖ * dist q c) ^ 2 := by
      rw [mul_pow, hl, hd]
      simp only [κ, cross, PiLp.sub_apply]
      nlinarith [sq_nonneg ((R 0 - Q 0) * (q 0 - c 0) + (R 1 - Q 1) * (q 1 - c 1))]
    have := sq_le_sq.1 lag
    rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) dist_nonneg)] at this
  have hDκ : -(|D| * (‖R - Q‖ * ρ)) ≤ D * κ := by
    have h1 : |D * κ| ≤ |D| * (‖R - Q‖ * ρ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hκ.trans
        (mul_le_mul_of_nonneg_left hq (norm_nonneg _))) (abs_nonneg _)
    linarith [neg_abs_le (D * κ)]
  rw [hsplit, mul_add]
  nlinarith [hside, hDκ]

/-- **A disc that keeps its radius away from the three side lines lies in the triangle.** -/
lemma closedBall_subset_of_sides {A B C c : Plane} {ρ : ℝ} (hD : cross (B - A) (C - A) ≠ 0)
    (h0 : ρ * ‖C - B‖ * |cross (B - A) (C - A)| ≤ cross (B - A) (C - A) * cross (C - B) (c - B))
    (h1 : ρ * ‖A - C‖ * |cross (B - A) (C - A)| ≤ cross (B - A) (C - A) * cross (A - C) (c - C))
    (h2 : ρ * ‖B - A‖ * |cross (B - A) (C - A)| ≤ cross (B - A) (C - A) * cross (B - A) (c - A)) :
    Metric.closedBall c ρ ⊆ convexHull ℝ {A, B, C} := by
  intro q hq
  rw [Metric.mem_closedBall] at hq
  have hD1 : cross (C - B) (A - B) = cross (B - A) (C - A) := by
    simp only [cross, PiLp.sub_apply]; ring
  have hD2 : cross (A - C) (B - C) = cross (B - A) (C - A) := by
    simp only [cross, PiLp.sub_apply]; ring
  refine mem_convexHull_of_sides hD (side_nonneg_of_mem (P := A) h0 hq) ?_ ?_
  · have := side_nonneg_of_mem (P := B) (Q := C) (R := A) (by rwa [hD1]) hq
    rwa [hD1] at this
  · have := side_nonneg_of_mem (P := C) (Q := A) (R := B) (by rwa [hD2]) hq
    rwa [hD2] at this

end Malfatti.Statement
