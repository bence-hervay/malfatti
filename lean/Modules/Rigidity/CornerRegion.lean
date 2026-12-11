import Modules.Rigidity.CornerDiscs

/-!
# Corner regions: the incircle and the discs outside it

These lemmas organise every packing that contains the incircle (the "incircle branch" of the
`n = 3, 4` case analysis).

* `eq_incircle_of_touches_all`: a disc touching all three sides is the incircle.
* `exists_cone`: the plane is covered by the three closed *corner cones* spanned by consecutive side
  normals; the cone of corner `c` is spanned by `u_{c+1}` and `u_{c+2}`.
* `r_le_sq_of_cone`: a disc in the triangle that does not overlap the incircle, with centre in the cone
  of corner `c`, has radius at most `t_c²` (the first chain disc of that corner).
* `incircle_two_cones`: three discs, one the incircle and the other two in the cones of *different*
  corners, have area at most `greedyArea T 3`.
-/

namespace Malfatti

open Variational Triangle

namespace Triangle

variable (T : Triangle)

/-- A disc touching all three sides is the incircle (sum the tangency equations with weights
`sin 4φᵢ`: the centre drops out and `r = 1`; then the centre is on two independent lines through 0). -/
lemma eq_incircle_of_touches_all {D : Disc} (h : ∀ k, TouchesSide T D k) : D = incircle := by
  have w0 := sin4_pos (T.pos 0) (T.lt_one 0)
  have w1 := sin4_pos (T.pos 1) (T.lt_one 1)
  have w2 := sin4_pos (T.pos 2) (T.lt_one 2)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have bx := T.weighted_normals_fst
  have byy := T.weighted_normals_snd
  unfold TouchesSide at h0 h1 h2
  simp only [dot, Disc.centre, normal_zero, normal_one, normal_two] at h0 h1 h2 bx byy
  -- weighted sum: `(w₀ + w₁ + w₂) r = w₀ + w₁ + w₂`
  have hr : (sin4 (T.t 0) + sin4 (T.t 1) + sin4 (T.t 2)) * (D.r - 1) = 0 := by
    linear_combination sin4 (T.t 0) * h0 + sin4 (T.t 1) * h1 + sin4 (T.t 2) * h2
      - D.x * bx - D.y * byy
  have hr1 : D.r = 1 := by
    have := (mul_eq_zero.1 hr).resolve_left (by linarith); linarith
  have hx : D.x = 0 := by linarith
  have hy : sin4 (T.t 2) * D.y = 0 := by rw [hx, hr1] at h1; linarith
  have hy0 : D.y = 0 := (mul_eq_zero.1 hy).resolve_left w2.ne'
  cases D
  simp only [incircle, Disc.mk.injEq] at hx hy0 hr1 ⊢
  exact ⟨hx, hy0, hr1⟩

/-- `u × p` is linear in `u`, so the weighted side normals give `∑ sin 4φₖ (u_k × p) = 0`. -/
lemma weighted_cross (p : ℝ × ℝ) :
    sin4 (T.t 0) * cross (T.normal 0) p + sin4 (T.t 1) * cross (T.normal 1) p
      + sin4 (T.t 2) * cross (T.normal 2) p = 0 := by
  have bx := T.weighted_normals_fst
  have byy := T.weighted_normals_snd
  simp only [cross]
  linear_combination p.2 * bx - p.1 * byy

/-- **The corner cones cover the plane.** For every `p` there is a corner `c` with
`u_{c+1} × p ≥ 0` and `p × u_{c+2} ≥ 0`, i.e. `p` is a non-negative combination of `u_{c+1}` and
`u_{c+2}`. -/
lemma exists_cone (p : ℝ × ℝ) :
    ∃ c : Fin 3, 0 ≤ cross (T.normal (c + 1)) p ∧ 0 ≤ cross p (T.normal (c + 2)) := by
  have w0 := sin4_pos (T.pos 0) (T.lt_one 0)
  have w1 := sin4_pos (T.pos 1) (T.lt_one 1)
  have w2 := sin4_pos (T.pos 2) (T.lt_one 2)
  have hw := T.weighted_cross p
  have anti : ∀ q, cross p q = -cross q p := fun q => by simp only [cross]; ring
  set s0 := cross (T.normal 0) p
  set s1 := cross (T.normal 1) p
  set s2 := cross (T.normal 2) p
  by_contra hno
  push Not at hno
  have c0 := hno 0
  have c1 := hno 1
  have c2 := hno 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, anti] at c0 c1 c2
  -- each corner fails: `s_{c+1} < 0` or `s_{c+2} > 0`; this forces all `s` of one strict sign
  by_cases h1 : s1 < 0
  · have h0 : s0 < 0 := by
      by_contra h0; rw [not_lt] at h0; have := c2 h0; linarith
    have h2 : s2 < 0 := by
      by_contra h2; rw [not_lt] at h2; have := c1 h2; linarith
    nlinarith [mul_neg_of_pos_of_neg w0 h0, mul_neg_of_pos_of_neg w1 h1,
      mul_neg_of_pos_of_neg w2 h2]
  · rw [not_lt] at h1
    have h2 : 0 < s2 := by have := c0 h1; linarith
    have h0 : 0 < s0 := by
      by_contra h0; rw [not_lt] at h0
      have := c1 (by linarith); linarith
    have h1' : 0 < s1 := by
      by_contra h1'; rw [not_lt] at h1'
      have := c2 h0.le; linarith
    nlinarith [mul_pos w0 h0, mul_pos w1 h1', mul_pos w2 h2]

/-- The algebra behind `r_le_sq_of_cone`, with the two unit normals `a`, `b` (angle `4φ`,
`⟪a, b⟫ = 2k² - 1`, `a × b = s > 0`) written out. With `A = p × b ≥ 0`, `B = a × p ≥ 0` one has
`s p = A a + B b`, so `s |p|² ≤ (A + B)(1 - r)` and `(A + B)² k² ≤ s² |p|²`. -/
lemma cone_radius_core {a1 a2 b1 b2 x y r s k : ℝ} (ha : a1 ^ 2 + a2 ^ 2 = 1)
    (hb : b1 ^ 2 + b2 ^ 2 = 1) (hab : a1 * b2 - a2 * b1 = s) (hcs : a1 * b1 + a2 * b2 = 2 * k ^ 2 - 1)
    (hs : 0 < s) (hk1 : k ^ 2 ≤ 1) (hA : 0 ≤ x * b2 - y * b1) (hB : 0 ≤ a1 * y - a2 * x)
    (hca : a1 * x + a2 * y + r ≤ 1) (hcb : b1 * x + b2 * y + r ≤ 1) (hr0 : 0 ≤ r)
    (hI : (r + 1) ^ 2 ≤ x ^ 2 + y ^ 2) : ((1 + r) * k) ^ 2 ≤ (1 - r) ^ 2 := by
  obtain ⟨A, hA'⟩ : ∃ A, A = x * b2 - y * b1 := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, B = a1 * y - a2 * x := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2, P2 = x ^ 2 + y ^ 2 := ⟨_, rfl⟩
  rw [← hA'] at hA
  rw [← hB'] at hB
  rw [← hP2] at hI
  have ex : s * x = A * a1 + B * b1 := by rw [hA', hB', ← hab]; ring
  have ey : s * y = A * a2 + B * b2 := by rw [hA', hB', ← hab]; ring
  have hsp : s * P2 = A * (a1 * x + a2 * y) + B * (b1 * x + b2 * y) := by
    rw [hP2, hA', hB', ← hab]; ring
  have hle1 : s * P2 ≤ (A + B) * (1 - r) := by
    have m1 := mul_le_mul_of_nonneg_left (by linarith : a1 * x + a2 * y ≤ 1 - r) hA
    have m2 := mul_le_mul_of_nonneg_left (by linarith : b1 * x + b2 * y ≤ 1 - r) hB
    linarith
  have hs2P : s ^ 2 * P2 = A ^ 2 + B ^ 2 + 2 * A * B * (2 * k ^ 2 - 1) := by
    rw [hP2]
    linear_combination (s * x + A * a1 + B * b1) * ex + (s * y + A * a2 + B * b2) * ey
      + A ^ 2 * ha + B ^ 2 * hb + 2 * A * B * hcs
  have hle2 : (A + B) ^ 2 * k ^ 2 ≤ s ^ 2 * P2 := by
    have e : A ^ 2 + B ^ 2 + 2 * A * B * (2 * k ^ 2 - 1) - (A + B) ^ 2 * k ^ 2
        = (A - B) ^ 2 * (1 - k ^ 2) := by ring
    have := mul_nonneg (sq_nonneg (A - B)) (sub_nonneg.2 hk1)
    linarith
  have hP2pos : 0 < P2 := by nlinarith [sq_nonneg r]
  have hsq : (s * P2) ^ 2 ≤ ((A + B) * (1 - r)) ^ 2 :=
    pow_le_pow_left₀ (mul_pos hs hP2pos).le hle1 2
  have h3 : s ^ 2 * P2 * (P2 * k ^ 2) ≤ s ^ 2 * P2 * (1 - r) ^ 2 := by
    have m1 := mul_le_mul_of_nonneg_right hsq (sq_nonneg k)
    have m2 := mul_le_mul_of_nonneg_right hle2 (sq_nonneg (1 - r))
    have e1 : (s * P2) ^ 2 * k ^ 2 = s ^ 2 * P2 * (P2 * k ^ 2) := by ring
    have e2 : ((A + B) * (1 - r)) ^ 2 * k ^ 2 = (A + B) ^ 2 * k ^ 2 * (1 - r) ^ 2 := by ring
    linarith
  have h4 : P2 * k ^ 2 ≤ (1 - r) ^ 2 := le_of_mul_le_mul_left h3 (mul_pos (pow_pos hs 2) hP2pos)
  have h5 := mul_le_mul_of_nonneg_right hI (sq_nonneg k)
  have e3 : ((1 + r) * k) ^ 2 = (r + 1) ^ 2 * k ^ 2 := by ring
  linarith

/-- **A disc outside the incircle is at most the first chain disc of its corner.** If `D` lies in the
triangle, does not overlap the incircle, and its centre is in the cone of corner `c`, then
`r ≤ t_c²`. (`cone_radius_core` gives `(1 + r) cos 2φ_c ≤ 1 - r`, i.e. `r ≤ tan² φ_c`.) -/
lemma r_le_sq_of_cone {D : Disc} (c : Fin 3) (hD : D.Inside T) (hr : 0 ≤ D.r)
    (hI : D.NoOverlap incircle) (h1 : 0 ≤ cross (T.normal (c + 1)) D.centre)
    (h2 : 0 ≤ cross D.centre (T.normal (c + 2))) : D.r ≤ T.t c ^ 2 := by
  have hs := sin4_pos (T.pos c) (T.lt_one c)
  have hab := T.cross_normal_corner c
  have hcs := T.dot_normal_corner c
  have ha := T.dot_normal_self (c + 1)
  have hb := T.dot_normal_self (c + 2)
  have hca := hD (c + 1)
  have hcb := hD (c + 2)
  have hr1 := Disc.radius_le_one hD
  have ht0 := T.pos c
  have ht1 := T.lt_one c
  have hk0 := cos2_pos ht0 ht1
  rw [cos4_eq] at hcs
  unfold Disc.NoOverlap incircle at hI
  simp only [dot, cross, Disc.centre] at hab hcs ha hb hca hcb h1 h2 hI
  have hk1 : cos2 (T.t c) ^ 2 ≤ 1 := by
    rw [cos2, div_pow, div_le_one (by positivity)]; nlinarith
  have core := cone_radius_core (by linarith [ha]) (by linarith [hb]) hab hcs hs hk1
    (by linarith [h2]) h1 hca hcb hr (by nlinarith [hI])
  have h6 : (1 + D.r) * cos2 (T.t c) ≤ 1 - D.r := by
    by_contra h; rw [not_le] at h
    have := mul_self_lt_mul_self (by linarith : 0 ≤ 1 - D.r) h
    nlinarith
  rw [cos2, mul_div_assoc', div_le_iff₀ (by positivity)] at h6
  nlinarith

end Triangle

/-! ### The incircle with discs in two different corner regions -/

/-- The incircle plus first chain discs in two different corners is a greedy candidate. -/
lemma one_add_two_le_greedyArea (T : Triangle) {c c' : Fin 3} (h : c ≠ c') :
    1 + T.t c ^ 4 + T.t c' ^ 4 ≤ greedyArea T 3 := by
  rcases Triangle.fin3_ne_cases h with rfl | rfl
  · have := chainArea_le_greedyArea T (Allocation.skip (c + 2))
    rw [chainArea_skip, Triangle.fin3_add_two_add_one, Triangle.fin3_add_two_add_two] at this
    linarith
  · have := chainArea_le_greedyArea T (Allocation.skip (c' + 2))
    rw [chainArea_skip, Triangle.fin3_add_two_add_one, Triangle.fin3_add_two_add_two] at this
    linarith

/-- **Incircle branch, discs in different corner regions.** If disc `0` of a three-disc packing is
the incircle and discs `1`, `2` have their centres in the cones of different corners, the packing is
no better than greedy. -/
theorem incircle_two_cones {T : Triangle} (P : Packing T 3) (h0 : P.disc 0 = Triangle.incircle)
    {c c' : Fin 3} (hcc : c ≠ c')
    (h1 : 0 ≤ cross (T.normal (c + 1)) (P.disc 1).centre ∧ 0 ≤ cross (P.disc 1).centre (T.normal (c + 2)))
    (h2 : 0 ≤ cross (T.normal (c' + 1)) (P.disc 2).centre ∧
      0 ≤ cross (P.disc 2).centre (T.normal (c' + 2))) :
    P.area ≤ greedyArea T 3 := by
  have r1 := T.r_le_sq_of_cone c (P.inside 1) (P.radius_nonneg 1)
    (by rw [← h0]; exact P.noOverlap (by decide)) h1.1 h1.2
  have r2 := T.r_le_sq_of_cone c' (P.inside 2) (P.radius_nonneg 2)
    (by rw [← h0]; exact P.noOverlap (by decide)) h2.1 h2.2
  have hP : P.area = (P.disc 0).r ^ 2 + (P.disc 1).r ^ 2 + (P.disc 2).r ^ 2 := by
    simp [Packing.area, Fin.sum_univ_three]
  rw [hP, h0]
  have q1 := pow_le_pow_left₀ (P.radius_nonneg 1) r1 2
  have q2 := pow_le_pow_left₀ (P.radius_nonneg 2) r2 2
  have := one_add_two_le_greedyArea T hcc
  simp only [Triangle.incircle]
  nlinarith

end Malfatti
