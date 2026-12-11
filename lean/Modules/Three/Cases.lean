import Modules.Three.Patterns
import Modules.Comparison.GreedyThree

/-!
# Three discs: the incircle with two corner discs, and the reduction to two contact patterns

By `Packing.RigidOptimal.three_cases` a rigid optimal packing of three discs is

* (A, B) the incircle and two discs touching two sides each, or
* (C) all pairs touching: the incircle, a disc touching two sides and one touching one side, or
* (D) all pairs touching: three discs touching two sides each.

This file disposes of A and B with lemmas that are already in Lean, and so reduces Melissen's conjecture
for `n = 3` to the patterns C and D (`melissen_three_of_cases`). It also shows that in pattern D the
three discs are not all in one corner (`not_three_same_corner`).

**A, B** (`area_le_of_incircle_two_corners`, no optimality needed). A disc touching two sides is a
corner disc `cornerDisc c ρ`, centred on the bisector of corner `c`.
* Different corners: each centre lies in the cone of its corner, so `ρ ≤ t_c²` by `r_le_sq_of_cone`,
  and `1 + t_c⁴ + t_{c'}⁴ ≤ G₃` (`one_add_two_le_greedyArea`).
* Same corner `c`: two corner discs of radii `ρ, ρ'` in one corner do not overlap iff
  `(t² ρ - ρ') (ρ - t² ρ') ≥ 0` (`same_corner_factor`). The incircle is the corner disc of radius `1`,
  so both radii are at most `t²` and one is at most `t²` times the other: the area is at most
  `1 + t⁴ + t⁸ ≤ G₃` (`Recursion.double_le`).
-/

namespace Malfatti

open Variational Rigid

namespace Triangle

variable (T : Triangle)

/-- The centre of a corner disc lies in the cone of its corner. -/
lemma cornerDisc_mem_cone (c : Fin 3) {ρ : ℝ} (hρ : ρ ≤ 1) :
    0 ≤ cross (T.normal (c + 1)) (T.cornerDisc c ρ).centre ∧
      0 ≤ cross (T.cornerDisc c ρ).centre (T.normal (c + 2)) := by
  have hs := T.cornerScale_nonneg c hρ
  have hx := T.cross_normal_corner c
  have hsin := (sin4_pos (T.pos c) (T.lt_one c)).le
  simp only [cross, Disc.centre, cornerDisc] at hx ⊢
  constructor
  · have e : (T.normal (c + 1)).1 * (T.cornerScale c ρ * ((T.normal (c + 1)).2 + (T.normal (c + 2)).2))
        - (T.normal (c + 1)).2 * (T.cornerScale c ρ * ((T.normal (c + 1)).1 + (T.normal (c + 2)).1))
        = T.cornerScale c ρ * ((T.normal (c + 1)).1 * (T.normal (c + 2)).2
          - (T.normal (c + 1)).2 * (T.normal (c + 2)).1) := by ring
    rw [e, hx]; exact mul_nonneg hs hsin
  · have e : T.cornerScale c ρ * ((T.normal (c + 1)).1 + (T.normal (c + 2)).1) * (T.normal (c + 2)).2
        - T.cornerScale c ρ * ((T.normal (c + 1)).2 + (T.normal (c + 2)).2) * (T.normal (c + 2)).1
        = T.cornerScale c ρ * ((T.normal (c + 1)).1 * (T.normal (c + 2)).2
          - (T.normal (c + 1)).2 * (T.normal (c + 2)).1) := by ring
    rw [e, hx]; exact mul_nonneg hs hsin

/-- **Two corner discs in one corner.** They do not overlap iff `(t² ρ - ρ') (ρ - t² ρ') ≥ 0`: one
radius is at most `t²` times the other. -/
lemma same_corner_factor (c : Fin 3) {ρ ρ' : ℝ}
    (h : (T.cornerDisc c ρ).NoOverlap (T.cornerDisc c ρ')) :
    0 ≤ (T.t c ^ 2 * ρ - ρ') * (ρ - T.t c ^ 2 * ρ') := by
  unfold Disc.NoOverlap at h
  simp only [cornerDisc_r] at h
  have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg (1 - T.t c ^ 2))
  rw [T.cornerDisc_dist_sq_same c ρ ρ'] at h2
  nlinarith [h2]

/-- With the factorisation, touching corner discs in one corner have radius ratio exactly `t²`. -/
lemma same_corner_touch (c : Fin 3) {ρ ρ' : ℝ}
    (h : Touches (T.cornerDisc c ρ) (T.cornerDisc c ρ')) :
    (T.t c ^ 2 * ρ - ρ') * (ρ - T.t c ^ 2 * ρ') = 0 := by
  unfold Touches at h
  simp only [cornerDisc_r] at h
  have h2 : (ρ + ρ') ^ 2 * (1 - T.t c ^ 2) ^ 2 = (ρ - ρ') ^ 2 * (1 + T.t c ^ 2) ^ 2 := by
    rw [h, T.cornerDisc_dist_sq_same c ρ ρ']
  nlinarith [h2]

end Triangle

namespace Packing

variable {T : Triangle}

/-- The area of a three-disc packing, listed in any order. -/
lemma area_three (P : Packing T 3) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    P.area = (P.disc i).r ^ 2 + (P.disc j).r ^ 2 + (P.disc k).r ^ 2 := by
  have hu : ({i, j, k} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _
      ((Finset.card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩).trans (Fintype.card_fin 3).symm)
  unfold area
  rw [← hu, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, add_assoc]

/-- **Cases A and B.** The incircle and two discs touching two sides each have area at most
`greedyArea T 3` (whatever their contacts). -/
theorem area_le_of_incircle_two_corners {P : Packing T 3} {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (hI : P.disc i = Triangle.incircle)
    (hj : (P.sidesOf j).card = 2) (hk : (P.sidesOf k).card = 2) : P.area ≤ greedyArea T 3 := by
  set ρ := (P.disc j).r with hρ_def
  set ρ' := (P.disc k).r with hρ'_def
  obtain ⟨c, hc⟩ := P.exists_eq_cornerDisc_of_card_sidesOf hj
  obtain ⟨c', hc'⟩ := P.exists_eq_cornerDisc_of_card_sidesOf hk
  rw [← hρ_def] at hc
  rw [← hρ'_def] at hc'
  have harea : P.area = 1 + ρ ^ 2 + ρ' ^ 2 := by
    rw [P.area_three hij hjk hik, hI, ← hρ_def, ← hρ'_def]; simp [Triangle.incircle]
  have hρ0 : 0 ≤ ρ := P.radius_nonneg j
  have hρ'0 : 0 ≤ ρ' := P.radius_nonneg k
  have hρ1 : ρ ≤ 1 := Disc.radius_le_one (P.inside j)
  have hρ'1 : ρ' ≤ 1 := Disc.radius_le_one (P.inside k)
  have hIj : (P.disc j).NoOverlap Triangle.incircle := hI ▸ P.noOverlap hij.symm
  have hIk : (P.disc k).NoOverlap Triangle.incircle := hI ▸ P.noOverlap hik.symm
  have hjk' : (P.disc j).NoOverlap (P.disc k) := P.noOverlap hjk
  rw [harea]
  by_cases hcc : c = c'
  · -- same corner: a chain of length two
    subst hcc
    set t := T.t c with ht_def
    have ht0 : 0 < t := T.pos c
    have ht1 : t < 1 := T.lt_one c
    have f1 := T.same_corner_factor c (ρ := ρ) (ρ' := 1)
      (by rw [T.cornerDisc_one c, ← hc]; exact hIj)
    have f2 := T.same_corner_factor c (ρ := ρ') (ρ' := 1)
      (by rw [T.cornerDisc_one c, ← hc']; exact hIk)
    have f3 := T.same_corner_factor c (ρ := ρ) (ρ' := ρ') (by rw [← hc, ← hc']; exact hjk')
    rw [← ht_def] at f1 f2 f3
    have ht2 : t ^ 2 < 1 := by nlinarith
    have a1 : ρ ≤ t ^ 2 := by
      by_contra h; push Not at h
      have : t ^ 2 * ρ - 1 < 0 := by nlinarith
      nlinarith
    have a2 : ρ' ≤ t ^ 2 := by
      by_contra h; push Not at h
      have : t ^ 2 * ρ' - 1 < 0 := by nlinarith
      nlinarith
    have hG := Recursion.double_le T c
    rw [← ht_def] at hG
    have ht4 : 0 ≤ t ^ 2 := by positivity
    rcases le_or_gt ρ' (t ^ 2 * ρ) with h | h
    · have b1 : ρ' ≤ t ^ 4 := by nlinarith
      have q1 : ρ ^ 2 ≤ t ^ 4 := by nlinarith
      have q2 : ρ' ^ 2 ≤ t ^ 8 := by nlinarith
      linarith
    · have h' : ρ ≤ t ^ 2 * ρ' := by
        by_contra h'; push Not at h'
        have := mul_neg_of_neg_of_pos (sub_neg.2 h) (sub_pos.2 h')
        linarith
      have b1 : ρ ≤ t ^ 4 := by nlinarith
      have q1 : ρ' ^ 2 ≤ t ^ 4 := by nlinarith
      have q2 : ρ ^ 2 ≤ t ^ 8 := by nlinarith
      linarith
  · -- different corners: each disc is at most the first chain disc of its corner
    have cj := T.cornerDisc_mem_cone c hρ1
    have ck := T.cornerDisc_mem_cone c' hρ'1
    rw [← hc] at cj
    rw [← hc'] at ck
    have r1 := T.r_le_sq_of_cone c (P.inside j) hρ0 hIj cj.1 cj.2
    have r2 := T.r_le_sq_of_cone c' (P.inside k) hρ'0 hIk ck.1 ck.2
    have q1 := pow_le_pow_left₀ hρ0 r1 2
    have q2 := pow_le_pow_left₀ hρ'0 r2 2
    have hG := one_add_two_le_greedyArea T hcc
    have e1 : (T.t c ^ 2) ^ 2 = T.t c ^ 4 := by ring
    have e2 : (T.t c' ^ 2) ^ 2 = T.t c' ^ 4 := by ring
    linarith

/-- **Three discs in one corner cannot touch pairwise.** Consecutive radii would have ratio `t²`,
and then the outer two have ratio `t⁴ ≠ t²`. -/
theorem not_three_same_corner (T : Triangle) (c : Fin 3) {ρ₁ ρ₂ ρ₃ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂)
    (h₃ : 0 < ρ₃) (h12 : Touches (T.cornerDisc c ρ₁) (T.cornerDisc c ρ₂))
    (h23 : Touches (T.cornerDisc c ρ₂) (T.cornerDisc c ρ₃))
    (h13 : Touches (T.cornerDisc c ρ₁) (T.cornerDisc c ρ₃)) : False := by
  have f12 := T.same_corner_touch c h12
  have f23 := T.same_corner_touch c h23
  have f13 := T.same_corner_touch c h13
  set a := T.t c ^ 2 with ha
  have ha0 : 0 < a := by rw [ha]; exact pow_pos (T.pos c) 2
  have ha1 : a < 1 := by have := T.pos c; have := T.lt_one c; nlinarith
  -- each pair: one radius is `a` times the other
  rcases mul_eq_zero.1 f12 with e12 | e12 <;> rcases mul_eq_zero.1 f23 with e23 | e23 <;>
    rcases mul_eq_zero.1 f13 with e13 | e13
  all_goals
    have s12 := sub_eq_zero.1 e12
    have s23 := sub_eq_zero.1 e23
    have s13 := sub_eq_zero.1 e13
    first
    | nlinarith [mul_pos ha0 h₁, mul_pos ha0 h₂, mul_pos ha0 h₃, mul_pos (mul_pos ha0 ha0) h₁,
        mul_pos (mul_pos ha0 ha0) h₂, mul_pos (mul_pos ha0 ha0) h₃, mul_pos (sub_pos.2 ha1) h₁,
        mul_pos (sub_pos.2 ha1) h₂, mul_pos (sub_pos.2 ha1) h₃]

end Packing

/-- **Melissen's conjecture for three discs, reduced to the contact patterns C and D.** Cases A and B
(the incircle with two corner discs) are closed by `area_le_of_incircle_two_corners`; zero radii by
`h2`, Melissen's conjecture for two discs. What remains:
* `hC`: the incircle, a disc touching two sides and a disc touching one side, pairwise touching;
* `hD`: three discs touching two sides each, pairwise touching. -/
theorem melissen_three_of_cases (h2 : MelissenConjecture 2)
    (hC : ∀ (T : Triangle) (P : Packing T 3), P.RigidOptimal →
      (∀ i j, i ≠ j → Touches (P.disc i) (P.disc j)) → ∀ i j, i ≠ j →
      P.disc i = Triangle.incircle → (P.sidesOf j).card = 2 →
      (∀ k, k ≠ i → k ≠ j → (P.sidesOf k).card = 1) → P.area ≤ greedyArea T 3)
    (hD : ∀ (T : Triangle) (P : Packing T 3), P.RigidOptimal →
      (∀ i j, i ≠ j → Touches (P.disc i) (P.disc j)) → (∀ i, (P.sidesOf i).card = 2) →
      P.area ≤ greedyArea T 3) :
    MelissenConjecture 3 := by
  refine melissen_three_of_rigid h2 fun T P hP => ?_
  rcases hP.three_cases with ⟨i, hI, h2, -⟩ | ⟨htouch, hD' | ⟨i, j, hij, hI, hj, hk⟩⟩
  · obtain ⟨j, k, hij, hjk, hik⟩ := Packing.fin3_exists_others i
    exact Packing.area_le_of_incircle_two_corners hij hjk hik hI (h2 j hij.symm) (h2 k hik.symm)
  · exact hD T P hP htouch hD'
  · exact hC T P hP htouch i j hij hI hj hk

end Malfatti
