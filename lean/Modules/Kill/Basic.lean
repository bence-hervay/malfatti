import Modules.Rigidity.Reduce
import Modules.Three.Cone

/-!
# Kill lemmas: shared plane geometry of discs

The kill lemmas (contact patterns of four discs that cannot occur) are proved in
`Modules.Kill`. This file collects the elementary facts about discs that they share. Everything is
phrased with squared distances, so no square roots appear.

* `Kill.overlap_of_mem` : a point in the open disc `D` and in the closed disc `E` forces `D`, `E` to
  overlap (triangle inequality, squared form).
* `Kill.three_common_point` : three pairwise non-overlapping discs of positive radius have no common
  point (two of them would be tangent at it, from the same side).
* `Kill.two_common_side_point` : two non-overlapping discs of positive radius in `T` have no common
  point on a side line.
* `Kill.cross_sq_of_touches` : Heron's formula for three mutually tangent discs:
  `((c_E - c_D) × (c_F - c_D))² = 4 r_D r_E r_F (r_D + r_E + r_F)`. In particular their centres are
  never collinear.
-/

namespace Malfatti

namespace Kill

open Variational Triangle

/-- Squared distance from a point to the centre of a disc. -/
def sqd (p : ℝ × ℝ) (D : Disc) : ℝ := (p.1 - D.x) ^ 2 + (p.2 - D.y) ^ 2

/-- Cauchy–Schwarz in the plane as an identity (Lagrange). -/
lemma lagrange (a1 a2 b1 b2 : ℝ) :
    (a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
  ring

/-- Squared triangle inequality: if `|a|² < R²` and `|b|² ≤ S²` with `R > 0`, `S ≥ 0`, then
`|a + b|² < (R + S)²`. -/
lemma sq_add_lt {a1 a2 b1 b2 R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S) (ha : a1 ^ 2 + a2 ^ 2 < R ^ 2)
    (hb : b1 ^ 2 + b2 ^ 2 ≤ S ^ 2) : (a1 + b1) ^ 2 + (a2 + b2) ^ 2 < (R + S) ^ 2 := by
  have hL := lagrange a1 a2 b1 b2
  -- `⟪a, b⟫ < R S` or `⟪a, b⟫ ≤ 0`
  have hab : a1 * b1 + a2 * b2 ≤ R * S := by
    by_contra h
    push Not at h
    have h0 : 0 ≤ R * S := mul_nonneg hR.le hS
    have h1 : (R * S) ^ 2 < (a1 * b1 + a2 * b2) ^ 2 := by nlinarith
    have h2 : (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) ≤ R ^ 2 * S ^ 2 :=
      mul_le_mul ha.le hb (by positivity) (by positivity)
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  nlinarith

/-- **A point in the open disc `D` and the closed disc `E` makes them overlap.** -/
lemma overlap_of_mem {D E : Disc} {p : ℝ × ℝ} (hD : 0 < D.r) (hE : 0 ≤ E.r)
    (hpD : sqd p D < D.r ^ 2) (hpE : sqd p E ≤ E.r ^ 2) : ¬ D.NoOverlap E := by
  unfold sqd at hpD hpE
  unfold Disc.NoOverlap
  have := sq_add_lt (a1 := D.x - p.1) (a2 := D.y - p.2) (b1 := p.1 - E.x) (b2 := p.2 - E.y) hD hE
    (by nlinarith) hpE
  push Not
  nlinarith

/-- `|u|² = 1` for a side normal, in squared form. -/
lemma normal_sq (T : Triangle) (k : Fin 3) : (T.normal k).1 ^ 2 + (T.normal k).2 ^ 2 = 1 := by
  have h := T.dot_normal_self k
  simp only [dot] at h
  linear_combination h

/-- `⟪u_k, v⟫ ≤ |v|` in squared form: if `|v|² ≤ R²` with `R ≥ 0` then `⟪u_k, v⟫ ≤ R`. -/
lemma normal_dot_le (T : Triangle) (k : Fin 3) {v1 v2 R : ℝ} (hR : 0 ≤ R)
    (hv : v1 ^ 2 + v2 ^ 2 ≤ R ^ 2) : (T.normal k).1 * v1 + (T.normal k).2 * v2 ≤ R := by
  have hL := lagrange (T.normal k).1 (T.normal k).2 v1 v2
  rw [normal_sq T k, one_mul] at hL
  nlinarith [sq_nonneg ((T.normal k).1 * v2 - (T.normal k).2 * v1)]

/-- Strict form of `normal_dot_le`. -/
lemma normal_dot_lt (T : Triangle) (k : Fin 3) {v1 v2 R : ℝ} (hR : 0 ≤ R)
    (hv : v1 ^ 2 + v2 ^ 2 < R ^ 2) : (T.normal k).1 * v1 + (T.normal k).2 * v2 < R := by
  have hL := lagrange (T.normal k).1 (T.normal k).2 v1 v2
  rw [normal_sq T k, one_mul] at hL
  nlinarith [sq_nonneg ((T.normal k).1 * v2 - (T.normal k).2 * v1)]

/-- A point of the open disc `D` lies strictly inside every half-plane of `T` when `D` is in `T`. -/
lemma dot_lt_of_mem {T : Triangle} {D : Disc} (hD : D.Inside T) (hr : 0 ≤ D.r) {p : ℝ × ℝ}
    (hp : sqd p D < D.r ^ 2) (k : Fin 3) : dot (T.normal k) p < 1 := by
  have hk := hD k
  unfold sqd at hp
  have := normal_dot_lt T k hr hp
  simp only [dot, Disc.centre] at hk ⊢
  linarith

/-- A point of the closed disc `D` lies in every closed half-plane of `T` when `D` is in `T`. -/
lemma dot_le_of_mem {T : Triangle} {D : Disc} (hD : D.Inside T) (hr : 0 ≤ D.r) {p : ℝ × ℝ}
    (hp : sqd p D ≤ D.r ^ 2) (k : Fin 3) : dot (T.normal k) p ≤ 1 := by
  have hk := hD k
  unfold sqd at hp
  have := normal_dot_le T k hr hp
  simp only [dot, Disc.centre] at hk ⊢
  linarith

/-- The algebraic core of `three_common_point`: vectors `a, b, o` (from the centres to the common
point) of lengths at most `R, S, U` (all positive) with `|a - b| ≥ R + S`, `|a - o| ≥ R + U` and
`|b - o| ≥ S + U` do not exist. -/
lemma three_common_core {a1 a2 b1 b2 o1 o2 R S U : ℝ} (hR : 0 < R) (hS : 0 < S) (hU : 0 < U)
    (ha : a1 ^ 2 + a2 ^ 2 ≤ R ^ 2) (hb : b1 ^ 2 + b2 ^ 2 ≤ S ^ 2) (ho : o1 ^ 2 + o2 ^ 2 ≤ U ^ 2)
    (hab : (R + S) ^ 2 ≤ (a1 - b1) ^ 2 + (a2 - b2) ^ 2)
    (hao : (R + U) ^ 2 ≤ (a1 - o1) ^ 2 + (a2 - o2) ^ 2)
    (hbo : (S + U) ^ 2 ≤ (b1 - o1) ^ 2 + (b2 - o2) ^ 2) : False := by
  -- polarisation: `⟪a, b⟫ ≤ -R S`, `⟪a, o⟫ ≤ -R U`, `⟪b, o⟫ ≤ -S U`
  have i1 : a1 * b1 + a2 * b2 ≤ -(R * S) := by
    have e : (a1 - b1) ^ 2 + (a2 - b2) ^ 2
        = (a1 ^ 2 + a2 ^ 2) + (b1 ^ 2 + b2 ^ 2) - 2 * (a1 * b1 + a2 * b2) := by ring
    have e' : (R + S) ^ 2 = R ^ 2 + S ^ 2 + 2 * (R * S) := by ring
    linarith
  have i3 : b1 * o1 + b2 * o2 ≤ -(S * U) := by
    have e : (b1 - o1) ^ 2 + (b2 - o2) ^ 2
        = (b1 ^ 2 + b2 ^ 2) + (o1 ^ 2 + o2 ^ 2) - 2 * (b1 * o1 + b2 * o2) := by ring
    have e' : (S + U) ^ 2 = S ^ 2 + U ^ 2 + 2 * (S * U) := by ring
    linarith
  have i2 : a1 * o1 + a2 * o2 ≤ -(R * U) := by
    have e : (a1 - o1) ^ 2 + (a2 - o2) ^ 2
        = (a1 ^ 2 + a2 ^ 2) + (o1 ^ 2 + o2 ^ 2) - 2 * (a1 * o1 + a2 * o2) := by ring
    have e' : (R + U) ^ 2 = R ^ 2 + U ^ 2 + 2 * (R * U) := by ring
    linarith
  -- equality in Cauchy–Schwarz: `S a + R b = 0` and `U a + R o = 0`
  have e1 : (S * a1 + R * b1) ^ 2 + (S * a2 + R * b2) ^ 2 ≤ 0 := by
    have ex : (S * a1 + R * b1) ^ 2 + (S * a2 + R * b2) ^ 2
        = S ^ 2 * (a1 ^ 2 + a2 ^ 2) + R ^ 2 * (b1 ^ 2 + b2 ^ 2) + 2 * (R * S) * (a1 * b1 + a2 * b2) := by
      ring
    have m1 := mul_le_mul_of_nonneg_left ha (sq_nonneg S)
    have m2 := mul_le_mul_of_nonneg_left hb (sq_nonneg R)
    have m3 := mul_le_mul_of_nonneg_left i1 (mul_pos hR hS).le
    nlinarith
  have e2 : (U * a1 + R * o1) ^ 2 + (U * a2 + R * o2) ^ 2 ≤ 0 := by
    have ex : (U * a1 + R * o1) ^ 2 + (U * a2 + R * o2) ^ 2
        = U ^ 2 * (a1 ^ 2 + a2 ^ 2) + R ^ 2 * (o1 ^ 2 + o2 ^ 2) + 2 * (R * U) * (a1 * o1 + a2 * o2) := by
      ring
    have m1 := mul_le_mul_of_nonneg_left ha (sq_nonneg U)
    have m2 := mul_le_mul_of_nonneg_left ho (sq_nonneg R)
    have m3 := mul_le_mul_of_nonneg_left i2 (mul_pos hR hU).le
    nlinarith
  have q1 := sq_nonneg (S * a1 + R * b1)
  have q2 := sq_nonneg (S * a2 + R * b2)
  have q3 := sq_nonneg (U * a1 + R * o1)
  have q4 := sq_nonneg (U * a2 + R * o2)
  have z1 : S * a1 + R * b1 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)
  have z2 : S * a2 + R * b2 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)
  have z3 : U * a1 + R * o1 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)
  have z4 : U * a2 + R * o2 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)
  -- then `R² ⟪b, o⟫ = S U |a|² ≥ 0`
  have key : R ^ 2 * (b1 * o1 + b2 * o2) = S * U * (a1 ^ 2 + a2 ^ 2) := by
    have hb1 : R * b1 = -(S * a1) := by linarith
    have hb2 : R * b2 = -(S * a2) := by linarith
    have ho1 : R * o1 = -(U * a1) := by linarith
    have ho2 : R * o2 = -(U * a2) := by linarith
    calc R ^ 2 * (b1 * o1 + b2 * o2) = (R * b1) * (R * o1) + (R * b2) * (R * o2) := by ring
      _ = _ := by rw [hb1, hb2, ho1, ho2]; ring
  have h0 : 0 ≤ R ^ 2 * (b1 * o1 + b2 * o2) := by rw [key]; positivity
  have h1 : R ^ 2 * (b1 * o1 + b2 * o2) ≤ R ^ 2 * (-(S * U)) :=
    mul_le_mul_of_nonneg_left i3 (by positivity)
  have h2 : 0 < R ^ 2 * (S * U) := by positivity
  linarith

/-- **Three discs cannot share a point.** Pairwise non-overlapping discs of positive radius have no
common point. -/
theorem three_common_point {D E F : Disc} (hD : 0 < D.r) (hE : 0 < E.r) (hF : 0 < F.r)
    (hDE : D.NoOverlap E) (hDF : D.NoOverlap F) (hEF : E.NoOverlap F) {p : ℝ × ℝ}
    (hpD : sqd p D ≤ D.r ^ 2) (hpE : sqd p E ≤ E.r ^ 2) (hpF : sqd p F ≤ F.r ^ 2) : False := by
  unfold sqd at hpD hpE hpF
  unfold Disc.NoOverlap at hDE hDF hEF
  exact three_common_core (a1 := p.1 - D.x) (a2 := p.2 - D.y) (b1 := p.1 - E.x) (b2 := p.2 - E.y)
    (o1 := p.1 - F.x) (o2 := p.2 - F.y) hD hE hF hpD hpE hpF (by nlinarith) (by nlinarith)
    (by nlinarith)

/-- A point of the closed disc `D` (in `T`) on the line of side `k` is the touching point:
`p = c_D + r_D u_k`. -/
lemma eq_of_side_point {T : Triangle} {D : Disc} (hr : 0 ≤ D.r) (hDT : D.Inside T) (k : Fin 3)
    {p : ℝ × ℝ} (hp : sqd p D ≤ D.r ^ 2) (hk : 1 ≤ dot (T.normal k) p) :
    p.1 - D.x = D.r * (T.normal k).1 ∧ p.2 - D.y = D.r * (T.normal k).2 := by
  have hu := normal_sq T k
  have hDk := hDT k
  unfold sqd at hp
  simp only [dot, Disc.centre] at hDk hk
  have hL := lagrange (T.normal k).1 (T.normal k).2 (p.1 - D.x) (p.2 - D.y)
  rw [hu, one_mul] at hL
  have hle := normal_dot_le T k hr hp
  have s : (T.normal k).1 * (p.1 - D.x) + (T.normal k).2 * (p.2 - D.y) = D.r := by linarith
  have hc2 : ((T.normal k).1 * (p.2 - D.y) - (T.normal k).2 * (p.1 - D.x)) ^ 2 ≤ 0 := by
    rw [s] at hL; linarith
  have c : (T.normal k).1 * (p.2 - D.y) - (T.normal k).2 * (p.1 - D.x) = 0 :=
    pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm hc2 (sq_nonneg _))
  constructor
  · linear_combination (T.normal k).1 * s - (T.normal k).2 * c - (p.1 - D.x) * hu
  · linear_combination (T.normal k).2 * s + (T.normal k).1 * c - (p.2 - D.y) * hu

/-- **Two discs cannot share a point of a side line.** Non-overlapping discs of positive radius in `T`
have no common point `p` with `⟪u_k, p⟫ ≥ 1`. (Both would be tangent to side `k` at `p`, from the same
side.) -/
theorem two_common_side_point {T : Triangle} {D E : Disc} (hD : 0 < D.r) (hE : 0 < E.r)
    (hDT : D.Inside T) (hET : E.Inside T) (hDE : D.NoOverlap E) {p : ℝ × ℝ} (k : Fin 3)
    (hpD : sqd p D ≤ D.r ^ 2) (hpE : sqd p E ≤ E.r ^ 2) (hk : 1 ≤ dot (T.normal k) p) : False := by
  obtain ⟨x1, y1⟩ := eq_of_side_point hD.le hDT k hpD hk
  obtain ⟨x2, y2⟩ := eq_of_side_point hE.le hET k hpE hk
  have hu := normal_sq T k
  unfold Disc.NoOverlap at hDE
  have : (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2 = (D.r - E.r) ^ 2 := by
    have ex : D.x - E.x = (E.r - D.r) * (T.normal k).1 := by linarith
    have ey : D.y - E.y = (E.r - D.r) * (T.normal k).2 := by linarith
    rw [ex, ey]; linear_combination (E.r - D.r) ^ 2 * hu
  nlinarith [mul_pos hD hE]

/-- **Heron for three mutually tangent discs.** With `p = c_E - c_D`, `q = c_F - c_D`:
`(p × q)² = 4 r_D r_E r_F (r_D + r_E + r_F)`. -/
theorem cross_sq_of_touches {D E F : Disc} (hDE : Touches D E) (hDF : Touches D F)
    (hEF : Touches E F) :
    ((E.x - D.x) * (F.y - D.y) - (E.y - D.y) * (F.x - D.x)) ^ 2
      = 4 * D.r * E.r * F.r * (D.r + E.r + F.r) := by
  unfold Touches at hDE hDF hEF
  have hL := lagrange (E.x - D.x) (E.y - D.y) (F.x - D.x) (F.y - D.y)
  -- polarisation: `⟪p, q⟫ = r_D² + r_D r_E + r_D r_F - r_E r_F`
  have hpq : (E.x - D.x) * (F.x - D.x) + (E.y - D.y) * (F.y - D.y)
      = D.r ^ 2 + D.r * E.r + D.r * F.r - E.r * F.r := by
    linear_combination (-1 / 2 : ℝ) * hDE - (1 / 2 : ℝ) * hDF + (1 / 2 : ℝ) * hEF
  have hp : (E.x - D.x) ^ 2 + (E.y - D.y) ^ 2 = (D.r + E.r) ^ 2 := by linear_combination -hDE
  have hq : (F.x - D.x) ^ 2 + (F.y - D.y) ^ 2 = (D.r + F.r) ^ 2 := by linear_combination -hDF
  rw [hpq, hp, hq] at hL
  linear_combination hL

/-- The centres of three mutually tangent discs of positive radius are not collinear. -/
theorem cross_ne_zero_of_touches {D E F : Disc} (hD : 0 < D.r) (hE : 0 < E.r) (hF : 0 < F.r)
    (hDE : Touches D E) (hDF : Touches D F) (hEF : Touches E F) :
    (E.x - D.x) * (F.y - D.y) - (E.y - D.y) * (F.x - D.x) ≠ 0 := by
  intro h
  have := cross_sq_of_touches hDE hDF hEF
  rw [h] at this
  have : 0 < 4 * D.r * E.r * F.r * (D.r + E.r + F.r) := by positivity
  linarith

end Kill

end Malfatti
