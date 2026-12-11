import Modules.Three.Side

/-!
# Glue (g2): a disc in the cone of corner `X` does not reach the side opposite `X`

The *cone* of corner `X` is the closed cone at the incentre spanned by the normals `u_{X+1}`, `u_{X+2}`
of the two sides through `X` (`0 ≤ u_{X+1} × c` and `0 ≤ c × u_{X+2}`). The three cones cover the plane
(`Triangle.exists_cone`). Inside the triangle, the cone of `X` is the kite with vertices the incentre,
the two touching points `u_{X+1}`, `u_{X+2}` and the vertex `X`.

**Theorem** (`Triangle.dot_add_r_lt_of_cone`). If `D` lies in the triangle and its centre `c ≠ 0` lies in
the cone of `X`, then `⟪u_X, c⟫ + r < 1`: `D` does not touch side `X`.

*Proof.* With `s = u_{X+1} × u_{X+2} = sin 4φ_X > 0`, `A = c × u_{X+2} ≥ 0`, `B = u_{X+1} × c ≥ 0` one has
`s c = A u_{X+1} + B u_{X+2}` (a planar identity). Taking inner products with the three normals,
`k = cos 4φ_X`, `c₁ = cos 4φ_{X+1}`, `c₂ = cos 4φ_{X+2}` and `M = s (1 - r)`:
* containment in sides `X + 1`, `X + 2`: `A + k B ≤ M` and `k A + B ≤ M`;
* the goal: `c₂ A + c₁ B < M`.
This is a linear programme in `(A, B)` over a kite with vertices `0`, `(M, 0)`, `(0, M)` and
`(M, M)/(1 + k)`, and the goal holds at every vertex because `c₁, c₂ < 1` and `c₁ + c₂ < 1 + k`
(`cos4_add_cos4_lt`, the strict form of `cos4_add_cos4_le`). Explicitly, for `A ≥ B`,
`M - c₂ A - c₁ B = (M - A - k B) + (1 - c₂)(A - B) + (1 + k - c₁ - c₂) B`, a sum of non-negative terms,
one of them positive since `(A, B) ≠ 0` (`cone_lp_core`).

Note that the incircle is excluded only through `c ≠ 0`: its centre is in every cone and it touches
every side. A disc that does not overlap the incircle has `|c| ≥ 1 + r > 0`
(`Triangle.not_touchesSide_of_cone`).

**Corollaries.**
* `Triangle.cone_ne_of_touchesSide`: a disc outside the incircle that touches side `k` has its centre in
  the cone of one of the two corners on side `k`, never in the cone of the corner opposite `k`.
* `Packing.sidesOf_subset_of_cone`: in a packing that contains the incircle, every other disc with
  centre in the cone of `X` touches only sides among `X + 1`, `X + 2`.
-/

namespace Malfatti

open Variational Triangle

/-- `cos 4φ < 1` for `t = tan φ > 0`. -/
lemma cos4_lt_one {t : ℝ} (h0 : 0 < t) : cos4 t < 1 := by
  unfold cos4
  rw [div_lt_one (by positivity)]
  nlinarith [sq_pos_of_pos h0]

/-- **Strict form of `cos4_add_cos4_le`**: in a (non-degenerate) triangle
`cos 4φ_b + cos 4φ_c < 1 + cos 4φ_a`. The slack is
`16 b c ((b + c)² - (1 - b c)²) / ((1 + b²)² (1 + c²)²)` and `1 - b c = a (b + c) < b + c`. -/
lemma cos4_add_cos4_lt (a b c : ℝ) (h : a * b + b * c + c * a = 1) (ha0 : 0 < a) (ha : a < 1)
    (hb : 0 < b) (hc : 0 < c) : cos4 b + cos4 c < 1 + cos4 a := by
  rw [← cos4_add_of_rel a b c h]
  have e : 1 + (cos4 b * cos4 c - sin4 b * sin4 c) - (cos4 b + cos4 c)
      = 16 * b * c * ((b + c - (1 - b * c)) * (b + c + (1 - b * c)))
        / ((1 + b ^ 2) ^ 2 * (1 + c ^ 2) ^ 2) := by
    unfold cos4 sin4; field_simp; ring
  have h1 : 0 < b + c - (1 - b * c) := by nlinarith
  have h2 : 0 < b + c + (1 - b * c) := by nlinarith
  have : 0 < 16 * b * c * ((b + c - (1 - b * c)) * (b + c + (1 - b * c)))
      / ((1 + b ^ 2) ^ 2 * (1 + c ^ 2) ^ 2) := by positivity
  linarith

/-- **The linear programme on the kite.** If `A, B ≥ 0` are not both zero, `A + k B ≤ M`,
`k A + B ≤ M`, `c₁, c₂ < 1` and `c₁ + c₂ < 1 + k`, then `c₂ A + c₁ B < M`. -/
lemma cone_lp_core {A B k c₁ c₂ M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A ∨ 0 < B)
    (h₁ : A + k * B ≤ M) (h₂ : k * A + B ≤ M) (hc₁ : c₁ < 1) (hc₂ : c₂ < 1)
    (hc : c₁ + c₂ < 1 + k) : c₂ * A + c₁ * B < M := by
  rcases le_total B A with hBA | hAB'
  · -- `M - c₂ A - c₁ B = (M - A - k B) + (1 - c₂)(A - B) + (1 + k - c₁ - c₂) B`
    have e : M - (c₂ * A + c₁ * B)
        = (M - (A + k * B)) + (1 - c₂) * (A - B) + (1 + k - c₁ - c₂) * B := by ring
    have t1 : 0 ≤ (1 - c₂) * (A - B) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ (1 + k - c₁ - c₂) * B := mul_nonneg (by linarith) hB
    rcases lt_or_eq_of_le hB with hB' | hB'
    · have : 0 < (1 + k - c₁ - c₂) * B := mul_pos (by linarith) hB'
      linarith
    · subst hB'
      have hA' : 0 < A := hAB.resolve_right (lt_irrefl 0)
      have : 0 < (1 - c₂) * (A - 0) := mul_pos (by linarith) (by linarith)
      linarith
  · -- the mirror image, `A ≤ B`
    have e : M - (c₂ * A + c₁ * B)
        = (M - (k * A + B)) + (1 - c₁) * (B - A) + (1 + k - c₁ - c₂) * A := by ring
    have t1 : 0 ≤ (1 - c₁) * (B - A) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ (1 + k - c₁ - c₂) * A := mul_nonneg (by linarith) hA
    rcases lt_or_eq_of_le hA with hA' | hA'
    · have : 0 < (1 + k - c₁ - c₂) * A := mul_pos (by linarith) hA'
      linarith
    · subst hA'
      have hB' : 0 < B := hAB.resolve_left (lt_irrefl 0)
      have : 0 < (1 - c₁) * (B - 0) := mul_pos (by linarith) (by linarith)
      linarith

/-- The planar identity `(a × b) ⟪v, p⟫ = (p × b) ⟪v, a⟫ + (a × p) ⟪v, b⟫`, i.e.
`(a × b) p = (p × b) a + (a × p) b`. -/
lemma cross_mul_dot (a b p v : ℝ × ℝ) :
    cross a b * dot v p = cross p b * dot v a + cross a p * dot v b := by
  simp only [cross, dot]; ring

namespace Triangle

variable (T : Triangle)

/-- **(g2) A disc in the cone of `X` stays away from the side opposite `X`.** If `D` lies in the
triangle and its centre `c ≠ 0` is in the cone of corner `X`, then `⟪u_X, c⟫ + r < 1`. -/
theorem dot_add_r_lt_of_cone (X : Fin 3) {D : Disc} (hD : D.Inside T) (hc : D.centre ≠ 0)
    (h₁ : 0 ≤ cross (T.normal (X + 1)) D.centre) (h₂ : 0 ≤ cross D.centre (T.normal (X + 2))) :
    dot (T.normal X) D.centre + D.r < 1 := by
  set c := D.centre with hc_def
  set A := cross c (T.normal (X + 2)) with hA_def
  set B := cross (T.normal (X + 1)) c with hB_def
  set s := sin4 (T.t X) with hs_def
  have hs : 0 < s := sin4_pos (T.pos X) (T.lt_one X)
  have hsc : cross (T.normal (X + 1)) (T.normal (X + 2)) = s := T.cross_normal_corner X
  -- `s ⟪v, c⟫ = A ⟪v, u_{X+1}⟫ + B ⟪v, u_{X+2}⟫` for the three normals `v`
  have eX := cross_mul_dot (T.normal (X + 1)) (T.normal (X + 2)) c (T.normal X)
  have e1 := cross_mul_dot (T.normal (X + 1)) (T.normal (X + 2)) c (T.normal (X + 1))
  have e2 := cross_mul_dot (T.normal (X + 1)) (T.normal (X + 2)) c (T.normal (X + 2))
  rw [hsc, T.dot_normal_opp_next X, T.dot_normal_opp_prev X] at eX
  rw [hsc, T.dot_normal_self, T.dot_normal_corner X] at e1
  rw [hsc, dot_comm (T.normal (X + 2)) (T.normal (X + 1)), T.dot_normal_corner X,
    T.dot_normal_self] at e2
  -- containment in the two sides through `X`
  have i1 : A + cos4 (T.t X) * B ≤ s * (1 - D.r) := by
    have := hD (X + 1); nlinarith
  have i2 : cos4 (T.t X) * A + B ≤ s * (1 - D.r) := by
    have := hD (X + 2); nlinarith
  -- `c ≠ 0` forces `(A, B) ≠ 0`
  have hAB : 0 < A ∨ 0 < B := by
    by_contra hno
    push Not at hno
    have hA0 : A = 0 := le_antisymm hno.1 h₂
    have hB0 : B = 0 := le_antisymm hno.2 h₁
    apply hc
    have ex := cross_mul_dot (T.normal (X + 1)) (T.normal (X + 2)) c (1, 0)
    have ey := cross_mul_dot (T.normal (X + 1)) (T.normal (X + 2)) c (0, 1)
    rw [hsc, ← hA_def, ← hB_def, hA0, hB0] at ex ey
    simp only [dot] at ex ey
    have hx : c.1 = 0 := by
      have : s * c.1 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hs.ne'
    have hy : c.2 = 0 := by
      have : s * c.2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hs.ne'
    exact Prod.ext hx hy
  have hrel := T.angle_sum_rotate X
  have hsum := cos4_add_cos4_lt (T.t X) (T.t (X + 1)) (T.t (X + 2)) hrel (T.pos X) (T.lt_one X)
    (T.pos _) (T.pos _)
  have key := cone_lp_core h₂ h₁ hAB i1 i2 (cos4_lt_one (T.pos (X + 1))) (cos4_lt_one (T.pos (X + 2)))
    hsum
  have : s * dot (T.normal X) c < s * (1 - D.r) := by rw [eX]; linarith
  have := lt_of_mul_lt_mul_left this hs.le
  linarith

/-- **(g2), contact form.** A disc in the triangle that does not overlap the incircle and has its centre
in the cone of corner `X` does not touch side `X`. -/
theorem not_touchesSide_of_cone (X : Fin 3) {D : Disc} (hD : D.Inside T) (hr : 0 ≤ D.r)
    (hI : D.NoOverlap incircle) (h₁ : 0 ≤ cross (T.normal (X + 1)) D.centre)
    (h₂ : 0 ≤ cross D.centre (T.normal (X + 2))) : ¬ TouchesSide T D X := by
  intro ht
  have hc : D.centre ≠ 0 := by
    intro h0
    have hx : D.x = 0 := congrArg Prod.fst h0
    have hy : D.y = 0 := congrArg Prod.snd h0
    unfold Disc.NoOverlap incircle at hI
    simp only [hx, hy] at hI
    nlinarith
  have := T.dot_add_r_lt_of_cone X hD hc h₁ h₂
  unfold TouchesSide at ht
  linarith

/-- A disc outside the incircle that touches side `k` has its centre in the cone of a corner on
side `k`: if the centre is in the cone of `X`, then `X ≠ k`. -/
theorem cone_ne_of_touchesSide {X k : Fin 3} {D : Disc} (hD : D.Inside T) (hr : 0 ≤ D.r)
    (hI : D.NoOverlap incircle) (hk : TouchesSide T D k)
    (h₁ : 0 ≤ cross (T.normal (X + 1)) D.centre) (h₂ : 0 ≤ cross D.centre (T.normal (X + 2))) :
    X ≠ k := by
  rintro rfl
  exact T.not_touchesSide_of_cone X hD hr hI h₁ h₂ hk

/-- A disc outside the incircle that touches side `k` has its centre in the cone of corner `k + 1` or
of corner `k + 2` (the two corners on side `k`). -/
theorem exists_cone_of_touchesSide {k : Fin 3} {D : Disc} (hD : D.Inside T) (hr : 0 ≤ D.r)
    (hI : D.NoOverlap incircle) (hk : TouchesSide T D k) :
    ∃ X, X ≠ k ∧ 0 ≤ cross (T.normal (X + 1)) D.centre ∧ 0 ≤ cross D.centre (T.normal (X + 2)) := by
  obtain ⟨X, h₁, h₂⟩ := T.exists_cone D.centre
  exact ⟨X, T.cone_ne_of_touchesSide hD hr hI hk h₁ h₂, h₁, h₂⟩

end Triangle

namespace Packing

variable {T : Triangle} {n : ℕ}

/-- In a packing containing the incircle (disc `i₀`), another disc `i` with centre in the cone of `X`
touches only sides among the two sides `X + 1`, `X + 2` through `X`. -/
theorem sidesOf_subset_of_cone (P : Packing T n) {i i₀ : Fin n} (hne : i ≠ i₀)
    (h₀ : P.disc i₀ = incircle) {X : Fin 3} (h₁ : 0 ≤ cross (T.normal (X + 1)) (P.disc i).centre)
    (h₂ : 0 ≤ cross (P.disc i).centre (T.normal (X + 2))) :
    P.sidesOf i ⊆ {X + 1, X + 2} := by
  intro k hk
  have hI : (P.disc i).NoOverlap incircle := h₀ ▸ P.noOverlap hne
  have hkX : X ≠ k :=
    T.cone_ne_of_touchesSide (P.inside i) (P.radius_nonneg i) hI (mem_sidesOf.1 hk) h₁ h₂
  have : k = X + 1 ∨ k = X + 2 := by
    clear hk h₁ h₂ hI h₀; revert hkX; revert X k; decide
  rcases this with rfl | rfl <;> simp

end Packing

end Malfatti
