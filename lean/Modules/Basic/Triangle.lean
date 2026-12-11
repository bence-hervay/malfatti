import Definitions.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle shapes: trigonometric identities in tan-quarter coordinates

The shape `T : Triangle` (`Definitions.Triangle`) has `t_X = tan φ_X`, `φ_X = (π - X) / 4`, with
`t₀ t₁ + t₁ t₂ + t₂ t₀ = 1`. This file proves the identities between the side normals that the rest
of the proof uses.

Why `tan ((π - X) / 4)`: consecutive circles of the chain inscribed in corner `X` have radius ratio
`(1 - sin (X/2)) / (1 + sin (X/2)) = t_X ^ 2` (see `Modules.Basic.Chain`). So every greedy radius is a
monomial or a simple rational function of a single `t_X`. The side normals are rational in the `t`s
too, so the whole problem is polynomial and no trigonometry is needed downstream.

* `cos4_add_of_rel`, `sin4_add_of_rel`: angle addition. If `φ_a + φ_b + φ_c = π/2`, i.e.
  `ab + bc + ca = 1`, then `4 φ_b + 4 φ_c = 2π - 4 φ_a`.
* `Triangle.dot_normal_succ`, `Triangle.cross_normal_succ`: the normal of side `m + 1` is the normal of
  side `m` turned by `4 φ_{m+2}`.
* `Triangle.weighted_normals_fst`, `Triangle.weighted_normals_snd`: `∑ sin (4 φᵢ) • u i = 0`.
-/

namespace Malfatti

/-- `cos (2 φ)` as a rational function of `t = tan φ`. -/
noncomputable def cos2 (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)

lemma cos4_sq_add_sin4_sq (t : ℝ) : cos4 t ^ 2 + sin4 t ^ 2 = 1 := by
  unfold cos4 sin4
  field_simp
  ring

lemma cos4_eq (t : ℝ) : cos4 t = 2 * cos2 t ^ 2 - 1 := by
  unfold cos4 cos2
  field_simp
  ring

lemma sin4_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < sin4 t := by
  unfold sin4
  have : 0 < 1 - t ^ 2 := by nlinarith
  positivity

lemma cos2_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < cos2 t := by
  unfold cos2
  have : 0 < 1 - t ^ 2 := by nlinarith
  positivity

/-- Angle addition in tan-quarter form: if `φ_a + φ_b + φ_c = π/2`, i.e. `ab + bc + ca = 1`,
then `cos (4 φ_b + 4 φ_c) = cos (2π - 4 φ_a) = cos (4 φ_a)`. The cofactor was found by polynomial
division modulo `ab + bc + ca - 1`; `linear_combination` checks it. -/
lemma cos4_add_of_rel (a b c : ℝ) (h : a * b + b * c + c * a = 1) :
    cos4 b * cos4 c - sin4 b * sin4 c = cos4 a := by
  unfold cos4 sin4
  field_simp
  linear_combination (-8 * (a * b + a * c - b * c + 1) * (a * b * c - a - b - c) *
    (a * b * c - a + b + c)) * h

/-- `sin (4 φ_b + 4 φ_c) = sin (2π - 4 φ_a) = - sin (4 φ_a)` when `ab + bc + ca = 1`. -/
lemma sin4_add_of_rel (a b c : ℝ) (h : a * b + b * c + c * a = 1) :
    sin4 b * cos4 c + cos4 b * sin4 c = - sin4 a := by
  have key : sin4 a + sin4 b * cos4 c + sin4 c * cos4 b = 0 := by
    unfold cos4 sin4
    field_simp
    linear_combination (-4 * (a * b * c - a - b - c) *
      (a * b * c - a * b - a * c - a + b * c + b + c - 1) *
      (a * b * c + a * b + a * c - a - b * c + b + c + 1)) * h
  linarith

namespace Triangle

variable (T : Triangle)

@[simp] lemma normal_zero : T.normal 0 = (1, 0) := rfl
@[simp] lemma normal_one : T.normal 1 = (cos4 (T.t 2), sin4 (T.t 2)) := rfl
@[simp] lemma normal_two : T.normal 2 = (cos4 (T.t 1), -sin4 (T.t 1)) := rfl

lemma dot_normal_self (i : Fin 3) : dot (T.normal i) (T.normal i) = 1 := by
  fin_cases i <;> simp [dot] <;> nlinarith [cos4_sq_add_sin4_sq (T.t 1), cos4_sq_add_sin4_sq (T.t 2)]

/-- Two-dimensional cross product `p × q` (the sine of the angle from `p` to `q`, for unit vectors). -/
def cross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

/-- The angle between the normals of sides `m` and `m + 1` is `π - X_{m+2} = 4 φ_{m+2}`. -/
lemma dot_normal_succ (m : Fin 3) :
    dot (T.normal m) (T.normal (m + 1)) = cos4 (T.t (m + 2)) := by
  have h := cos4_add_of_rel (T.t 0) (T.t 1) (T.t 2) T.angle_sum
  fin_cases m <;> simp [dot]
  linarith

/-- The normal of side `m + 1` is the normal of side `m` turned anticlockwise by `4 φ_{m+2}`. -/
lemma cross_normal_succ (m : Fin 3) :
    cross (T.normal m) (T.normal (m + 1)) = sin4 (T.t (m + 2)) := by
  have h := sin4_add_of_rel (T.t 0) (T.t 1) (T.t 2) T.angle_sum
  fin_cases m <;> simp [cross]
  linarith

/-- The sides balance with weights `sin (4 φᵢ)`: `∑ sin (4 φᵢ) • u i = 0`. With the incircle at the
origin these weights are proportional to the side lengths. -/
lemma weighted_normals_fst :
    sin4 (T.t 0) * (T.normal 0).1 + sin4 (T.t 1) * (T.normal 1).1 + sin4 (T.t 2) * (T.normal 2).1
      = 0 := by
  have h := sin4_add_of_rel (T.t 0) (T.t 1) (T.t 2) T.angle_sum
  simp only [normal_zero, normal_one, normal_two]
  linarith

lemma weighted_normals_snd :
    sin4 (T.t 0) * (T.normal 0).2 + sin4 (T.t 1) * (T.normal 1).2 + sin4 (T.t 2) * (T.normal 2).2
      = 0 := by
  simp only [normal_zero, normal_one, normal_two]
  ring

end Triangle

end Malfatti
