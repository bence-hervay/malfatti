import Modules.Kill.Basic

/-!
# Kill lemma 4(a), 4(c): the incircle and the three corner regions

* **4(a)** (`Kill.incircle_unique`): at most one disc of a packing touches all three sides; it is the
  incircle (`Triangle.eq_incircle_of_touches_all`).
* **4(c)** (`Kill.incircle_corners`): if disc `i₀` is the incircle, there is a corner assignment
  `X : Fin n → Fin 3` such that every other disc touches only the two sides `X i + 1`, `X i + 2` at its
  corner, and discs assigned to different corners do not touch.

The corner of a disc is the corner whose *cone* contains its centre (the cone of `X` is spanned by the
normals `u_{X+1}`, `u_{X+2}` of the sides through `X`; `Triangle.exists_cone`). The side statement is
`Packing.sidesOf_subset_of_cone`. The new ingredient is a strict form of the cone condition.

**Strict cone lemma** (`Triangle.lt_cross_of_cone`). A disc of radius `r > 0` in `T`, outside the
incircle, with centre `c` in the cone of `X`, satisfies `u_{X+1} × c > r` and `c × u_{X+2} > r`: the
disc stays strictly on one side of the line through the incentre and the touching point of either side
at `X`. *Proof.* Write `s c = α u_{X+1} + β u_{X+2}` (`s = sin 4φ_X`, `α, β ≥ 0`), `P = ⟪u_{X+1}, c⟫`,
`Q = ⟪u_{X+2}, c⟫`, so `|c|² = P² + β² = Q² + α²`. Suppose `β ≤ r`. If `P ≥ 0` then
`β² ≥ (1 + r)² - (1 - r)² = 4 r > r²`. If `P < 0` then `κ = cos 4φ_X < 0`, `α < -κ β ≤ β ≤ r` and
`Q > 0`, so `α² ≥ 4 r > r²`. Either way `r > 4`, impossible since `r ≤ 1`.

Two discs in the cones of different corners `X ≠ Y` lie on opposite sides of the line through the
incentre and the touching point of the common side, each at distance more than its radius, so they do
not touch (`Triangle.not_touches_of_cone_ne`).
-/

namespace Malfatti

open Variational Triangle

namespace Kill

/-- **The algebra of the strict cone lemma.** `s P = α + κ β`, `s Q = κ α + β`, `N = P² + β² = Q² + α²`,
`P + r ≤ 1`, `Q + r ≤ 1`, `(1 + r)² ≤ N`, `0 < r ≤ 1` (and `s > 0`, `s² + κ² = 1`, `α, β ≥ 0`)
force `r < β`. -/
lemma cone_strict_core {s κ α β P Q N r : ℝ} (hs : 0 < s) (hsk : s ^ 2 + κ ^ 2 = 1) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hP : s * P = α + κ * β) (hQ : s * Q = κ * α + β) (hNP : N = P ^ 2 + β ^ 2)
    (hNQ : N = Q ^ 2 + α ^ 2) (hPr : P + r ≤ 1) (hQr : Q + r ≤ 1) (hN : (1 + r) ^ 2 ≤ N)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : r < β := by
  by_contra hβr
  push Not at hβr
  have hβ2 : β ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hβ hβr 2
  rcases le_or_gt 0 P with hP0 | hP0
  · -- `P ≥ 0`: then `β² ≥ 4 r`
    have hP2 : P ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ hP0 (by linarith) 2
    nlinarith
  · -- `P < 0`: then `κ < 0`, `α < -κ β ≤ β` and `Q > 0`, so `α² ≥ 4 r`
    have hsP : s * P < 0 := mul_neg_of_pos_of_neg hs hP0
    have hκβ : κ * β < -α := by linarith
    have hκ1 : -1 ≤ κ := by nlinarith [sq_nonneg s]
    have hκ0 : κ < 0 := by
      by_contra h; push Not at h
      have : 0 ≤ κ * β := mul_nonneg h hβ
      linarith
    have hαβ : α ≤ β := by nlinarith
    have hQ0 : 0 < Q := by
      -- `s Q = κ α + β > -κ² β + β = s² β ≥ 0`
      have h1 : κ * α ≥ -(κ ^ 2 * β) := by nlinarith
      have hβ0 : 0 < β := by
        by_contra h; push Not at h
        have : β = 0 := le_antisymm h hβ
        rw [this] at hκβ; linarith
      have : 0 < s * Q := by nlinarith
      exact pos_of_mul_pos_right this hs.le
    have hQ2 : Q ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ hQ0.le (by linarith) 2
    have hα2 : α ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hα (hαβ.trans hβr) 2
    nlinarith

end Kill

namespace Triangle

variable (T : Triangle)

/-- **Strict cone lemma.** A disc of positive radius in `T`, outside the incircle, with centre `c` in
the cone of corner `X`, keeps a positive margin from both bounding rays:
`r < u_{X+1} × c` and `r < c × u_{X+2}`. -/
theorem lt_cross_of_cone (X : Fin 3) {D : Disc} (hD : D.Inside T) (hr : 0 < D.r)
    (hI : D.NoOverlap incircle) (h1 : 0 ≤ cross (T.normal (X + 1)) D.centre)
    (h2 : 0 ≤ cross D.centre (T.normal (X + 2))) :
    D.r < cross (T.normal (X + 1)) D.centre ∧ D.r < cross D.centre (T.normal (X + 2)) := by
  have hs := sin4_pos (T.pos X) (T.lt_one X)
  have hsk := cos4_sq_add_sin4_sq (T.t X)
  have hab := T.cross_normal_corner X
  have hk := T.dot_normal_corner X
  have ha := Kill.normal_sq T (X + 1)
  have hb := Kill.normal_sq T (X + 2)
  have hr1 := Disc.radius_le_one hD
  have hca := hD (X + 1)
  have hcb := hD (X + 2)
  have eP := cross_mul_dot (T.normal (X + 1)) (T.normal (X + 2)) D.centre (T.normal (X + 1))
  have eQ := cross_mul_dot (T.normal (X + 1)) (T.normal (X + 2)) D.centre (T.normal (X + 2))
  unfold Disc.NoOverlap incircle at hI
  simp only [dot, cross, Disc.centre] at hab hk hca hcb eP eQ h1 h2 hI ⊢
  have hLa := Kill.lagrange (T.normal (X + 1)).1 (T.normal (X + 1)).2 D.x D.y
  have hLb := Kill.lagrange (T.normal (X + 2)).1 (T.normal (X + 2)).2 D.x D.y
  rw [ha, one_mul] at hLa
  rw [hb, one_mul] at hLb
  rw [hab] at eP eQ
  have hN : (1 + D.r) ^ 2 ≤ D.x ^ 2 + D.y ^ 2 := by
    have e : (D.x - 0) ^ 2 + (D.y - 0) ^ 2 = D.x ^ 2 + D.y ^ 2 := by ring
    have e' : (1 + D.r) ^ 2 = (D.r + 1) ^ 2 := by ring
    linarith
  have hP : sin4 (T.t X) * ((T.normal (X + 1)).1 * D.x + (T.normal (X + 1)).2 * D.y)
      = (D.x * (T.normal (X + 2)).2 - D.y * (T.normal (X + 2)).1)
        + cos4 (T.t X) * ((T.normal (X + 1)).1 * D.y - (T.normal (X + 1)).2 * D.x) := by
    linear_combination eP + (D.x * (T.normal (X + 2)).2 - D.y * (T.normal (X + 2)).1) * ha
      + ((T.normal (X + 1)).1 * D.y - (T.normal (X + 1)).2 * D.x) * hk
  have hQ : sin4 (T.t X) * ((T.normal (X + 2)).1 * D.x + (T.normal (X + 2)).2 * D.y)
      = cos4 (T.t X) * (D.x * (T.normal (X + 2)).2 - D.y * (T.normal (X + 2)).1)
        + ((T.normal (X + 1)).1 * D.y - (T.normal (X + 1)).2 * D.x) := by
    linear_combination eQ + (D.x * (T.normal (X + 2)).2 - D.y * (T.normal (X + 2)).1) * hk
      + ((T.normal (X + 1)).1 * D.y - (T.normal (X + 1)).2 * D.x) * hb
  have hNP : D.x ^ 2 + D.y ^ 2 = ((T.normal (X + 1)).1 * D.x + (T.normal (X + 1)).2 * D.y) ^ 2
      + ((T.normal (X + 1)).1 * D.y - (T.normal (X + 1)).2 * D.x) ^ 2 := by
    linear_combination -hLa
  have hNQ : D.x ^ 2 + D.y ^ 2 = ((T.normal (X + 2)).1 * D.x + (T.normal (X + 2)).2 * D.y) ^ 2
      + (D.x * (T.normal (X + 2)).2 - D.y * (T.normal (X + 2)).1) ^ 2 := by
    linear_combination -hLb
  have hsk' : sin4 (T.t X) ^ 2 + cos4 (T.t X) ^ 2 = 1 := by linarith
  have hPr : (T.normal (X + 1)).1 * D.x + (T.normal (X + 1)).2 * D.y + D.r ≤ 1 := hca
  have hQr : (T.normal (X + 2)).1 * D.x + (T.normal (X + 2)).2 * D.y + D.r ≤ 1 := hcb
  constructor
  · exact Kill.cone_strict_core hs hsk' h2 h1 hP hQ hNP hNQ hPr hQr hN hr hr1
  · exact Kill.cone_strict_core hs hsk' h1 h2 (by linear_combination hQ) (by linear_combination hP)
      hNQ hNP hQr hPr hN hr hr1

/-- If `D` is strictly on the left of the line through `0` and `u_k` and `E` strictly on the right,
each by more than its radius, they do not touch. -/
theorem not_touches_of_sep (k : Fin 3) {D E : Disc} (hrD : 0 < D.r) (hrE : 0 < E.r)
    (h1 : D.r < cross D.centre (T.normal k)) (h2 : E.r < cross (T.normal k) E.centre) :
    ¬ Touches D E := by
  intro ht
  have hu := Kill.normal_sq T k
  unfold Touches at ht
  simp only [cross, Disc.centre] at h1 h2
  have hL := Kill.lagrange (T.normal k).1 (T.normal k).2 (E.x - D.x) (E.y - D.y)
  rw [hu, one_mul] at hL
  have hc : D.r + E.r < (T.normal k).1 * (E.y - D.y) - (T.normal k).2 * (E.x - D.x) := by linarith
  have hpos : 0 < D.r + E.r := by linarith
  have : (D.r + E.r) ^ 2 < ((T.normal k).1 * (E.y - D.y) - (T.normal k).2 * (E.x - D.x)) ^ 2 :=
    pow_lt_pow_left₀ hc hpos.le two_ne_zero
  nlinarith [sq_nonneg ((T.normal k).1 * (E.x - D.x) + (T.normal k).2 * (E.y - D.y))]

/-- **Discs in the cones of different corners do not touch.** -/
theorem not_touches_of_cone_ne {X Y : Fin 3} (hXY : X ≠ Y) {D E : Disc} (hD : D.Inside T)
    (hE : E.Inside T) (hrD : 0 < D.r) (hrE : 0 < E.r) (hDI : D.NoOverlap incircle)
    (hEI : E.NoOverlap incircle) (hD1 : 0 ≤ cross (T.normal (X + 1)) D.centre)
    (hD2 : 0 ≤ cross D.centre (T.normal (X + 2))) (hE1 : 0 ≤ cross (T.normal (Y + 1)) E.centre)
    (hE2 : 0 ≤ cross E.centre (T.normal (Y + 2))) : ¬ Touches D E := by
  have sD := T.lt_cross_of_cone X hD hrD hDI hD1 hD2
  have sE := T.lt_cross_of_cone Y hE hrE hEI hE1 hE2
  rcases fin3_ne_cases hXY with rfl | rfl
  · -- `Y = X + 1`: the common side is `X + 2 = Y + 1`
    have h := sE.1
    rw [fin3_add_one_add_one] at h
    exact T.not_touches_of_sep (X + 2) hrD hrE sD.2 h
  · -- `X = Y + 1`: the common side is `Y + 2 = X + 1`
    have h := sD.1
    rw [fin3_add_one_add_one] at h
    exact fun ht => T.not_touches_of_sep (Y + 2) hrE hrD sE.2 h (Rigid.touches_symm ht)

end Triangle

namespace Kill

variable {T : Triangle} {n : ℕ}

/-- **Lemma 4(a).** Two discs of a packing that both touch all three sides are the same disc. -/
theorem incircle_unique (P : Packing T n) {i j : Fin n} (hi : ∀ k, TouchesSide T (P.disc i) k)
    (hj : ∀ k, TouchesSide T (P.disc j) k) : i = j := by
  by_contra hij
  have h : (P.disc i).NoOverlap (P.disc j) := P.noOverlap hij
  rw [T.eq_incircle_of_touches_all hi, T.eq_incircle_of_touches_all hj] at h
  norm_num [Disc.NoOverlap, Triangle.incircle] at h

/-- **Lemma 4(c).** In a packing with positive radii in which disc `i₀` touches all three sides (so it
is the incircle), there is a corner assignment `X` such that every other disc touches no side `X i`
(only the two sides `X i + 1`, `X i + 2` at its corner), and two other discs that touch are assigned
the same corner. -/
theorem incircle_corners (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {i₀ : Fin n}
    (h₀ : ∀ k, TouchesSide T (P.disc i₀) k) :
    ∃ X : Fin n → Fin 3, (∀ i, i ≠ i₀ → ¬ TouchesSide T (P.disc i) (X i)) ∧
      ∀ i j, i ≠ i₀ → j ≠ i₀ → Touches (P.disc i) (P.disc j) → X i = X j := by
  have hI := T.eq_incircle_of_touches_all h₀
  choose X hX using fun i => T.exists_cone (P.disc i).centre
  have hno : ∀ i, i ≠ i₀ → (P.disc i).NoOverlap incircle := fun i hi => by
    have h : (P.disc i).NoOverlap (P.disc i₀) := P.noOverlap hi
    rwa [hI] at h
  refine ⟨X, fun i hi => ?_, fun i j hi hj ht => ?_⟩
  · exact T.not_touchesSide_of_cone (X i) (P.inside i) (P.radius_nonneg i) (hno i hi) (hX i).1
      (hX i).2
  · by_contra hne
    exact T.not_touches_of_cone_ne hne (P.inside i) (P.inside j) (hr i) (hr j) (hno i hi) (hno j hj)
      (hX i).1 (hX i).2 (hX j).1 (hX j).2 ht

end Kill

end Malfatti
