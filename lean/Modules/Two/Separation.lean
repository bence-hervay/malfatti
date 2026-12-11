import Modules.Basic.Chain

/-!
# Separation: the centre of a disc in a triangle is close to the incentre

The basic estimate behind the separating-line technique. Let `D` be a disc of radius `r` and centre
`c` in the normalised triangle (incircle = unit circle at the origin), and let

  `d = min_k cos (2 φ_k) = min_k (1 - t_k²) / (1 + t_k²)`.

Then for every vector `q` with `|q| ≤ d`

  `r + ⟪q, c⟫ ≤ 1`                                                     (`Separation.add_dot_le_one`)

and in particular `d |c| ≤ 1 - r` (take `q = d c / |c|`). For `q = 0` this is `Disc.radius_le_one`.

Geometrically: the centres of radius-`r` discs fill the triangle `(1 - r) T` (homothety about the
incentre), and the vertex of `T` farthest from the incentre is at distance `1 / d`
(`1 / sin (X/2)` for the smallest angle `X`).

**Proof (LP duality).** The disc of radius `d` about the origin lies in the triangle
`K = conv (u₀, u₁, u₂)` spanned by the unit normals: the edge of `K` opposite `u_k` is a chord
subtending the angle `4 φ_k`, at distance `cos (2 φ_k) ≥ d` from the origin. So `q` is a convex
combination `∑ a_k u_k`, and the three containment inequalities `⟪u_k, c⟫ + r ≤ 1` combine to the claim.
Explicitly, with `S_k = sin (4 φ_k)` and `W = S₀ + S₁ + S₂`, the (unnormalised) barycentric weights are

  `a_k = S_k + q × (u_{k+1} - u_{k+2})`,

and `a_k ≥ 0` is Cauchy–Schwarz: `|q × v| ≤ |q| |v| ≤ cos (2 φ_k) · 2 sin (2 φ_k) = S_k` for
`v = u_{k+1} - u_{k+2}`. The identity `∑ a_k (1 - r - ⟪u_k, c⟫) = W (1 - r - ⟪q, c⟫)` holds modulo
`Triangle.weighted_normals_fst`: the difference of the two sides is a multiple of it.
-/

namespace Malfatti

open Triangle

namespace Separation

/-- Lagrange's identity in the plane: `(p × v)² ≤ |p|² |v|²`. -/
lemma cross_sq_le (p v : ℝ × ℝ) : cross p v ^ 2 ≤ dot p p * dot v v := by
  unfold cross dot
  nlinarith [sq_nonneg (p.1 * v.1 + p.2 * v.2)]

/-- `cos² (2φ) · (2 - 2 cos (4φ)) = sin² (4φ)`: the chord `u_{k+1} - u_{k+2}` has length `2 sin (2 φ_k)`. -/
lemma cos2_sq_mul_chord (t : ℝ) : cos2 t ^ 2 * (2 - 2 * cos4 t) = sin4 t ^ 2 := by
  unfold cos2 cos4 sin4
  have : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- Squared length of the chord between the normals of the two sides at corner `k`. -/
lemma chord_sq (T : Triangle) (k : Fin 3) :
    dot (T.normal (k + 1) - T.normal (k + 2)) (T.normal (k + 1) - T.normal (k + 2))
      = 2 - 2 * cos4 (T.t k) := by
  have h1 := T.dot_normal_self (k + 1)
  have h2 := T.dot_normal_self (k + 2)
  have h12 := T.dot_normal_corner k
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at h1 h2 h12 ⊢
  linear_combination h1 + h2 - 2 * h12

/-- The barycentric weight of `u_k` in the decomposition of `q` is nonnegative when `|q| ≤ d`. -/
lemma weight_nonneg (T : Triangle) (k : Fin 3) {q : ℝ × ℝ} {d : ℝ} (hd0 : 0 ≤ d)
    (hdk : d ≤ cos2 (T.t k)) (hq : dot q q ≤ d ^ 2) :
    0 ≤ sin4 (T.t k) + cross q (T.normal (k + 1) - T.normal (k + 2)) := by
  set v := T.normal (k + 1) - T.normal (k + 2)
  have hv : dot v v = 2 - 2 * cos4 (T.t k) := chord_sq T k
  have hv0 : 0 ≤ dot v v := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hS := sin4_pos (T.pos k) (T.lt_one k)
  have hd2 : d ^ 2 ≤ cos2 (T.t k) ^ 2 := pow_le_pow_left₀ hd0 hdk 2
  have hcs := cross_sq_le q v
  have hsq : cross q v ^ 2 ≤ sin4 (T.t k) ^ 2 := by
    rw [← cos2_sq_mul_chord, ← hv]
    calc cross q v ^ 2 ≤ dot q q * dot v v := hcs
      _ ≤ d ^ 2 * dot v v := mul_le_mul_of_nonneg_right hq hv0
      _ ≤ cos2 (T.t k) ^ 2 * dot v v := mul_le_mul_of_nonneg_right hd2 hv0
  nlinarith

/-- **Key lemma.** If `|q| ≤ d ≤ cos (2 φ_k)` for every corner `k`, then every disc `D` in the triangle
satisfies `r + ⟪q, c⟫ ≤ 1`. (For `q = 0` this is `Disc.radius_le_one`.) -/
theorem add_dot_le_one {T : Triangle} {D : Disc} (hD : D.Inside T) {q : ℝ × ℝ} {d : ℝ}
    (hd0 : 0 ≤ d) (hd : ∀ k, d ≤ cos2 (T.t k)) (hq : dot q q ≤ d ^ 2) :
    D.r + dot q D.centre ≤ 1 := by
  have a0 := weight_nonneg T 0 hd0 (hd 0) hq
  have a1 := weight_nonneg T 1 hd0 (hd 1) hq
  have a2 := weight_nonneg T 2 hd0 (hd 2) hq
  have g0 := hD 0
  have g1 := hD 1
  have g2 := hD 2
  have hR : sin4 (T.t 0) + sin4 (T.t 1) * cos4 (T.t 2) + sin4 (T.t 2) * cos4 (T.t 1) = 0 := by
    have := T.weighted_normals_fst; simp only [normal_zero, normal_one, normal_two] at this; linarith
  have w0 := sin4_pos (T.pos 0) (T.lt_one 0)
  have w1 := sin4_pos (T.pos 1) (T.lt_one 1)
  have w2 := sin4_pos (T.pos 2) (T.lt_one 2)
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    normal_zero, normal_one, normal_two, cross, dot, Disc.centre, Prod.fst_sub, Prod.snd_sub]
    at a0 a1 a2 g0 g1 g2 ⊢
  -- `∑ a_k (1 - r - ⟪u_k, c⟫) = W (1 - r - ⟪q, c⟫)`, modulo `hR`
  have key : (sin4 (T.t 0) + sin4 (T.t 1) + sin4 (T.t 2)) * (1 - D.r - (q.1 * D.x + q.2 * D.y))
      = (sin4 (T.t 0) + (q.1 * (sin4 (T.t 2) - -sin4 (T.t 1)) - q.2 * (cos4 (T.t 2) - cos4 (T.t 1))))
          * (1 - D.r - (1 * D.x + 0 * D.y))
        + (sin4 (T.t 1) + (q.1 * (-sin4 (T.t 1) - 0) - q.2 * (cos4 (T.t 1) - 1)))
          * (1 - D.r - (cos4 (T.t 2) * D.x + sin4 (T.t 2) * D.y))
        + (sin4 (T.t 2) + (q.1 * (0 - sin4 (T.t 2)) - q.2 * (1 - cos4 (T.t 2))))
          * (1 - D.r - (cos4 (T.t 1) * D.x + -sin4 (T.t 1) * D.y)) := by
    linear_combination (D.x - D.x * q.1 - D.y * q.2) * hR
  have hW : 0 < sin4 (T.t 0) + sin4 (T.t 1) + sin4 (T.t 2) := by linarith
  have hsum : 0 ≤ (sin4 (T.t 0) + sin4 (T.t 1) + sin4 (T.t 2)) * (1 - D.r - (q.1 * D.x + q.2 * D.y)) := by
    rw [key]
    have e0 : 0 ≤ 1 - D.r - (1 * D.x + 0 * D.y) := by linarith
    have e1 : 0 ≤ 1 - D.r - (cos4 (T.t 2) * D.x + sin4 (T.t 2) * D.y) := by linarith
    have e2 : 0 ≤ 1 - D.r - (cos4 (T.t 1) * D.x + -sin4 (T.t 1) * D.y) := by linarith
    have := mul_nonneg a0 e0
    have := mul_nonneg a1 e1
    have := mul_nonneg a2 e2
    linarith
  nlinarith [hsum, hW]

end Separation

end Malfatti
