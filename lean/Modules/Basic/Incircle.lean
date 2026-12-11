import Modules.Basic.Disc
import Mathlib.Algebra.BigOperators.Fin

/-!
# One disc: the incircle is the largest disc in a triangle

The proof is LP duality in one line. Add the three containment inequalities
`⟪u i, c⟫ + r ≤ 1` with the positive weights `sin (4 φᵢ)`. The weighted normals sum to zero
(`Triangle.weighted_normals_fst/snd`), so the centre drops out and `r ≤ 1` is left.
-/

namespace Malfatti

open Triangle

/-- Every disc in the normalised triangle has radius at most the inradius `1`. -/
theorem Disc.radius_le_one {T : Triangle} {D : Disc} (hD : D.Inside T) : D.r ≤ 1 := by
  have w0 := sin4_pos (T.pos 0) (T.lt_one 0)
  have w1 := sin4_pos (T.pos 1) (T.lt_one 1)
  have w2 := sin4_pos (T.pos 2) (T.lt_one 2)
  have h0 := mul_le_mul_of_nonneg_left (hD 0) w0.le
  have h1 := mul_le_mul_of_nonneg_left (hD 1) w1.le
  have h2 := mul_le_mul_of_nonneg_left (hD 2) w2.le
  have centre_drops :
      sin4 (T.t 0) * (dot (T.normal 0) D.centre + D.r)
        + sin4 (T.t 1) * (dot (T.normal 1) D.centre + D.r)
        + sin4 (T.t 2) * (dot (T.normal 2) D.centre + D.r)
      = (sin4 (T.t 0) + sin4 (T.t 1) + sin4 (T.t 2)) * D.r := by
    simp only [dot, Disc.centre]
    linear_combination D.x * T.weighted_normals_fst + D.y * T.weighted_normals_snd
  have hw : 0 < sin4 (T.t 0) + sin4 (T.t 1) + sin4 (T.t 2) := by linarith
  have : (sin4 (T.t 0) + sin4 (T.t 1) + sin4 (T.t 2)) * D.r
      ≤ (sin4 (T.t 0) + sin4 (T.t 1) + sin4 (T.t 2)) * 1 := by linarith
  exact le_of_mul_le_mul_left this hw

/-- A single disc has area at most that of the incircle. -/
theorem Packing.area_le_one {T : Triangle} (P : Packing T 1) : P.area ≤ 1 := by
  simp only [Packing.area, Fin.sum_univ_one]
  have h := Disc.radius_le_one (P.inside 0)
  have h0 := P.radius_nonneg 0
  nlinarith

end Malfatti
