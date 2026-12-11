import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Triangle shapes in tan-quarter coordinates

Normalise a triangle so that its incircle is the unit circle centred at the origin. For each angle `X`
put `φ_X = (π - X) / 4 ∈ (0, π/4)` and `t_X = tan φ_X ∈ (0, 1)`. The three `φ_X` add up to `π/2`, so

  `t₀ t₁ + t₁ t₂ + t₂ t₀ = 1`,

and every such triple with entries in `(0, 1)` is the shape of exactly one triangle up to similarity.

Side `i` is opposite angle `Xᵢ`. Its outward unit normal `u i` points at the angle
`0`, `π - X₂ = 4 φ₂` or `4 φ₂ + 4 φ₀ = 2π - 4 φ₁` for `i = 0, 1, 2`, and the side is the line
`⟪u i, p⟫ = 1`. The cosine and sine of `4 φ` are rational functions of `t = tan φ`, so no trigonometric
function appears in the definitions.
-/

namespace Malfatti

/-- `cos (4 φ)` as a rational function of `t = tan φ`. -/
noncomputable def cos4 (t : ℝ) : ℝ := ((1 - t ^ 2) ^ 2 - 4 * t ^ 2) / (1 + t ^ 2) ^ 2

/-- `sin (4 φ)` as a rational function of `t = tan φ`. -/
noncomputable def sin4 (t : ℝ) : ℝ := 4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2

/-- The shape of a triangle: `t i = tan ((π - Xᵢ) / 4)` for its three angles `X₀, X₁, X₂`. -/
structure Triangle where
  /-- The tan-quarter coordinates of the three angles. -/
  t : Fin 3 → ℝ
  /-- Each angle is less than `π`. -/
  pos : ∀ i, 0 < t i
  /-- Each angle is positive. -/
  lt_one : ∀ i, t i < 1
  /-- The angles add up to `π`. -/
  angle_sum : t 0 * t 1 + t 1 * t 2 + t 2 * t 0 = 1

/-- Euclidean inner product on `ℝ × ℝ`, written out. -/
def dot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

namespace Triangle

variable (T : Triangle)

/-- Outward unit normal of side `i` of the normalised triangle (unit incircle at the origin). -/
noncomputable def normal : Fin 3 → ℝ × ℝ :=
  ![(1, 0), (cos4 (T.t 2), sin4 (T.t 2)), (cos4 (T.t 1), -sin4 (T.t 1))]

end Triangle

end Malfatti
