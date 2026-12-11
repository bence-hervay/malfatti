import Definitions.Triangle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Discs and packings in a normalised triangle

A disc is a centre and a radius. Everything is phrased with polynomial inequalities (no square roots):
* two discs are `NoOverlap` when the squared centre distance is at least the squared sum of the radii;
* a disc lies in the triangle when, for every side `i`, `⟪u i, centre⟫ + r ≤ 1` (the normals are unit).

A `Packing T n` is a family of `n` such discs inside the triangle `T` that pairwise do not overlap.
Its `area` is `∑ r²`, the total area divided by `π`, in units where the inradius is `1`.
-/

namespace Malfatti

/-- A closed disc in the plane, with centre `(x, y)` and radius `r`. -/
structure Disc where
  /-- The first coordinate of the centre. -/
  x : ℝ
  /-- The second coordinate of the centre. -/
  y : ℝ
  /-- The radius. -/
  r : ℝ

namespace Disc

/-- The centre of a disc. -/
def centre (D : Disc) : ℝ × ℝ := (D.x, D.y)

/-- Two discs have disjoint interiors (touching is allowed). -/
def NoOverlap (D E : Disc) : Prop := (D.r + E.r) ^ 2 ≤ (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2

/-- `D` lies in the normalised triangle of shape `T` (unit incircle centred at the origin). -/
def Inside (T : Triangle) (D : Disc) : Prop := ∀ i, dot (T.normal i) D.centre + D.r ≤ 1

end Disc

/-- A packing of `n` discs in the triangle `T`: radii are non-negative, every disc lies in `T`, and no
two discs overlap. -/
structure Packing (T : Triangle) (n : ℕ) where
  /-- The discs. -/
  disc : Fin n → Disc
  /-- Every radius is non-negative. -/
  radius_nonneg : ∀ i, 0 ≤ (disc i).r
  /-- Every disc lies in the triangle. -/
  inside : ∀ i, (disc i).Inside T
  /-- Two different discs do not overlap. -/
  noOverlap : Pairwise fun i j => (disc i).NoOverlap (disc j)

namespace Packing

variable {T : Triangle} {n : ℕ}

/-- Total area of the packing divided by `π` (inradius `1`). -/
def area (P : Packing T n) : ℝ := ∑ i, (P.disc i).r ^ 2

end Packing

end Malfatti
