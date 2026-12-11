import Modules.Kill.Side

/-!
# Separation lemmas for the "K4 minus an edge" patterns

Three separation statements kill contact patterns of four discs of the form "K4 minus an edge". All
are proved with the gap trapezoid and the cell of a corner disc (`Modules.Kill.Side`):

* **Row of three** (`Kill.row_of_three`): three pairwise touching discs on one side `k`; the middle one
  (by position along `k`) lies in the gap trapezoid of the outer two, so it touches no other side, and
  neither does a fourth disc touching it.
* **The Malfatti circles separate** (`Kill.malfatti_separates`): with discs `A`, `B`, `C` at the corners
  `X + 1`, `X + 2`, `X`, `A` touching `B`, a disc `w` on side `X` cannot touch `C`: according to the
  position of its touching point, `w` lies in the cell of `A`, in the gap trapezoid of `A` and `B`, or in
  the cell of `B`, and none of these regions lets a disc touching `w` reach `C`'s sides.
* **The gap disc is unique** (`Kill.gap_unique`): with the incircle `I` and a disc `P` at corner `X`
  touching it, a disc on a side `k` through `X` touching `I` and `P` lies between them (not in the cell of
  `P`, which would then contain `I`; not beyond `I`, which would then be a middle disc touching three
  sides). Between them its position solves `s² = ρ (s - D)²` with a unique admissible root (Ford
  relations), so two different such discs would stand at the same place.
-/

namespace Malfatti

namespace Kill

open Variational Triangle

variable {T : Triangle} {n : ℕ}

/-- Touching discs of positive radius are different discs of the packing. -/
lemma ne_of_touches (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {a b : Fin n}
    (h : Touches (P.disc a) (P.disc b)) : a ≠ b := by
  rintro rfl
  unfold Touches at h
  have := hr a
  nlinarith

/-- Of three different reals, one lies strictly between the other two. -/
lemma between3 {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((x < y ∧ y < z) ∨ (z < y ∧ y < x)) ∨ ((y < x ∧ x < z) ∨ (z < x ∧ x < y)) ∨
      ((x < z ∧ z < y) ∨ (y < z ∧ z < x)) := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3 <;>
    first
    | (exfalso; linarith)
    | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

/-- For a disc on side `k` and another side `j`: `⟪u_j, c⟫ + r ⟪u_j, u_k⟫ = ⟪u_j, u_k⟫ + (u_k × u_j) x`
(the value of `⟪u_j, ·⟫` at the touching point on `k`). -/
lemma dot_touchPt {D : Disc} {k : Fin 3} (j : Fin 3) (h : TouchesSide T D k) :
    dot (T.normal j) D.centre + D.r * dot (T.normal j) (T.normal k)
      = dot (T.normal j) (T.normal k) + cross (T.normal k) (T.normal j) * sx T k D.centre := by
  rw [dot_frame j k, sh_of_touchesSide h]; ring

/-! ### Row of three -/

/-- **Row of three.** Three pairwise touching discs `p, q, w` on side `k` and a fourth disc `v`: one of
the three (the middle one) touches no side other than `k`, and if `v` touches it, neither does `v`. -/
theorem row_of_three (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {p q w v : Fin n} {k : Fin 3}
    (hpq : p ≠ q) (hpw : p ≠ w) (hpv : p ≠ v) (hqw : q ≠ w) (hqv : q ≠ v) (hwv : w ≠ v)
    (tpq : Touches (P.disc p) (P.disc q)) (tpw : Touches (P.disc p) (P.disc w))
    (tqw : Touches (P.disc q) (P.disc w)) (sp : TouchesSide T (P.disc p) k)
    (sq : TouchesSide T (P.disc q) k) (sw : TouchesSide T (P.disc w) k) :
    ∃ m, (m = p ∨ m = q ∨ m = w) ∧ (∀ k', k' ≠ k → ¬ TouchesSide T (P.disc m) k') ∧
      (Touches (P.disc v) (P.disc m) → ∀ k', k' ≠ k → ¬ TouchesSide T (P.disc v) k') := by
  have d1 := sx_ne sp sq (P.noOverlap hpq) (hr p) (hr q)
  have d2 := sx_ne sp sw (P.noOverlap hpw) (hr p) (hr w)
  have d3 := sx_ne sq sw (P.noOverlap hqw) (hr q) (hr w)
  rcases between3 d1 d2 d3 with h | h | h
  · -- `q` is the middle one
    obtain ⟨A, B⟩ := middle_kill' P hr hpq.symm hqw sp sw sq tpw h
    exact ⟨q, Or.inr (Or.inl rfl), A, fun ht => B v hpv.symm hwv.symm (Rigid.touches_symm ht)⟩
  · -- `p` is the middle one
    obtain ⟨A, B⟩ := middle_kill' P hr hpq hpw sq sw sp tqw h
    exact ⟨p, Or.inl rfl, A, fun ht => B v hqv.symm hwv.symm (Rigid.touches_symm ht)⟩
  · -- `w` is the middle one
    obtain ⟨A, B⟩ := middle_kill' P hr hpw.symm hqw.symm sp sq sw tpq h
    exact ⟨w, Or.inr (Or.inr rfl), A, fun ht => B v hpv.symm hqv.symm (Rigid.touches_symm ht)⟩

/-! ### The Malfatti circles separate -/

/-- **The Malfatti circles separate.** Let `A`, `B`, `C` be discs at the corners `X + 1`, `X + 2`, `X`, with
`A` touching `B`, and `w` a fourth disc on side `X` (the side through the corners of `A` and `B`). Then
`w` does not touch `C`. -/
theorem malfatti_separates (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {X : Fin 3}
    {a b c w : Fin n} (hac : a ≠ c) (hbc : b ≠ c) (hwa : w ≠ a) (hwb : w ≠ b)
    (ha : TouchesSide T (P.disc a) (X + 1 + 1) ∧ TouchesSide T (P.disc a) (X + 1 + 2))
    (hb : TouchesSide T (P.disc b) (X + 2 + 1) ∧ TouchesSide T (P.disc b) (X + 2 + 2))
    (hc : TouchesSide T (P.disc c) (X + 1) ∧ TouchesSide T (P.disc c) (X + 2))
    (tab : Touches (P.disc a) (P.disc b)) (hw : TouchesSide T (P.disc w) X) :
    ¬ Touches (P.disc w) (P.disc c) := by
  intro twc
  have haX : TouchesSide T (P.disc a) X := by have := ha.2; rwa [fin3_add_one_add_two] at this
  have hbX : TouchesSide T (P.disc b) X := by have := hb.1; rwa [fin3_add_two_add_one] at this
  -- the cell of `A` (corner `X + 1`)
  by_cases hA : dot (T.normal (X + 2)) (P.disc a).centre + (P.disc a).r * cos4 (T.t (X + 1))
      < dot (T.normal (X + 2)) (P.disc w).centre + (P.disc w).r * cos4 (T.t (X + 1))
  · have hcw := mem_cell_of_side P hr hwa ha.1 ha.2
      (Or.inr ⟨(fin3_add_one_add_two X).symm, (fin3_add_one_add_one X).symm⟩) hw hA
    have hcc := Poly.mem_of_touches (cell_covered P ha.1 ha.2) hr (W := (· = a)) hwa hac.symm hcw
      twc
    exact not_touchesSide_of_mem_cell (Disc.radius_le_one (P.inside a)) (P.inside c) hcc hc.1
  -- the cell of `B` (corner `X + 2`)
  by_cases hB : dot (T.normal (X + 1)) (P.disc b).centre + (P.disc b).r * cos4 (T.t (X + 2))
      < dot (T.normal (X + 1)) (P.disc w).centre + (P.disc w).r * cos4 (T.t (X + 2))
  · have hcw := mem_cell_of_side P hr hwb hb.1 hb.2
      (Or.inl ⟨(fin3_add_two_add_one X).symm, (fin3_add_two_add_two X).symm⟩) hw hB
    have hcc := Poly.mem_of_touches (cell_covered P hb.1 hb.2) hr (W := (· = b)) hwb hbc.symm hcw
      twc
    exact not_touchesSide_of_mem_cell (Disc.radius_le_one (P.inside b)) (P.inside c) hcc hc.2
  -- otherwise `w` stands between `A` and `B` on side `X`
  push Not at hA hB
  have k2 : dot (T.normal (X + 2)) (T.normal X) = cos4 (T.t (X + 1)) := by
    have := T.dot_normal_succ (X + 2)
    rwa [fin3_add_two_add_one, fin3_add_two_add_two] at this
  have k1 : dot (T.normal (X + 1)) (T.normal X) = cos4 (T.t (X + 2)) := by
    rw [dot_comm]; exact T.dot_normal_succ X
  have b2 : cross (T.normal X) (T.normal (X + 2)) < 0 := by
    have := T.cross_normal_succ (X + 2)
    rw [fin3_add_two_add_one, fin3_add_two_add_two] at this
    have hs := sin4_pos (T.pos (X + 1)) (T.lt_one (X + 1))
    have e : cross (T.normal X) (T.normal (X + 2)) = -cross (T.normal (X + 2)) (T.normal X) := by
      simp only [cross]; ring
    rw [e, this]; linarith
  have b1 : 0 < cross (T.normal X) (T.normal (X + 1)) := by
    rw [T.cross_normal_succ]; exact sin4_pos (T.pos (X + 2)) (T.lt_one (X + 2))
  have fa := dot_touchPt (X + 2) haX
  have fw2 := dot_touchPt (X + 2) hw
  have fb := dot_touchPt (X + 1) hbX
  have fw1 := dot_touchPt (X + 1) hw
  rw [k2] at fa fw2
  rw [k1] at fb fw1
  have h1 : sx T X (P.disc a).centre ≤ sx T X (P.disc w).centre := by
    have : cross (T.normal X) (T.normal (X + 2)) * (sx T X (P.disc w).centre
        - sx T X (P.disc a).centre) ≤ 0 := by linarith
    nlinarith
  have h2 : sx T X (P.disc w).centre ≤ sx T X (P.disc b).centre := by
    have : cross (T.normal X) (T.normal (X + 1)) * (sx T X (P.disc w).centre
        - sx T X (P.disc b).centre) ≤ 0 := by linarith
    nlinarith
  have n1 := sx_ne haX hw (P.noOverlap hwa.symm) (hr a) (hr w)
  have n2 := sx_ne hw hbX (P.noOverlap hwb) (hr w) (hr b)
  obtain ⟨-, B⟩ := middle_kill P hr hwa hwb haX hbX hw tab (lt_of_le_of_ne h1 n1)
    (lt_of_le_of_ne h2 n2)
  have hX1 : X + 1 ≠ X := by fin_cases X <;> decide
  exact B c hac.symm hbc.symm twc (X + 1) hX1 hc.1

/-! ### The gap disc is unique -/

/-- The algebra of the gap: two admissible roots of `s² = ρ (s - D)²` agree. -/
lemma gap_core {β ρ D su sw : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hD : β * D < 0) (hu : β * su < 0)
    (hw : β * sw < 0) (eu : su ^ 2 = ρ * (su - D) ^ 2) (ew : sw ^ 2 = ρ * (sw - D) ^ 2) :
    su = sw := by
  have e : (su - sw) * ((su + sw) * (1 - ρ) + 2 * ρ * D) = 0 := by linear_combination eu - ew
  have hne : (su + sw) * (1 - ρ) + 2 * ρ * D ≠ 0 := by
    intro h0
    have : β * ((su + sw) * (1 - ρ) + 2 * ρ * D) = (β * su + β * sw) * (1 - ρ) + 2 * ρ * (β * D) := by
      ring
    rw [h0, mul_zero] at this
    nlinarith [mul_pos (by linarith : 0 < -(β * su + β * sw)) (by linarith : 0 < 1 - ρ),
      mul_pos hρ0 (by linarith : 0 < -(β * D))]
  have := (mul_eq_zero.1 e).resolve_right hne
  linarith

/-- **The gap disc is unique.** With the incircle `I` (touching all three sides) and a disc `P` at corner
`X` touching it, two discs on a side `k` through `X` that both touch `I` and `P` are the same disc. -/
theorem gap_unique (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {iI iP u w : Fin n} {X k : Fin 3}
    (huw : u ≠ w) (hk : k = X + 1 ∨ k = X + 2) (hI : ∀ k, TouchesSide T (P.disc iI) k)
    (hP : TouchesSide T (P.disc iP) (X + 1) ∧ TouchesSide T (P.disc iP) (X + 2))
    (tPI : Touches (P.disc iP) (P.disc iI))
    (hu : TouchesSide T (P.disc u) k) (tuI : Touches (P.disc u) (P.disc iI))
    (tuP : Touches (P.disc u) (P.disc iP))
    (hw : TouchesSide T (P.disc w) k) (twI : Touches (P.disc w) (P.disc iI))
    (twP : Touches (P.disc w) (P.disc iP)) : False := by
  obtain ⟨j, hkj⟩ : ∃ j, (k = X + 1 ∧ j = X + 2) ∨ (k = X + 2 ∧ j = X + 1) := by
    rcases hk with rfl | rfl
    · exact ⟨X + 2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨X + 1, Or.inr ⟨rfl, rfl⟩⟩
  have hjk : j ≠ k := by
    rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases X <;> decide
  have hPk : TouchesSide T (P.disc iP) k := by
    rcases hkj with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hP.1
    · exact hP.2
  have hPj : TouchesSide T (P.disc iP) j := by
    rcases hkj with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hP.2
    · exact hP.1
  have hκ : dot (T.normal j) (T.normal k) = cos4 (T.t X) := by
    rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [dot_comm]; exact T.dot_normal_corner X
    · exact T.dot_normal_corner X
  have hβ : cross (T.normal k) (T.normal j) ≠ 0 := cross_normal_ne_zero hjk
  set κ := cos4 (T.t X)
  set β := cross (T.normal k) (T.normal j)
  -- the incircle
  have eI := T.eq_incircle_of_touches_all hI
  have rI : (P.disc iI).r = 1 := by rw [eI]; rfl
  have cI : (P.disc iI).centre = 0 := by rw [eI]; rfl
  have xI : sx T k (P.disc iI).centre = 0 := by rw [cI]; simp [sx, cross]
  have nPI := ne_of_touches P hr tPI
  have nuI := ne_of_touches P hr tuI
  have nuP := ne_of_touches P hr tuP
  have nwI := ne_of_touches P hr twI
  have nwP := ne_of_touches P hr twP
  -- the radius `ρ` of `P` is `t² < 1`
  set ρ := (P.disc iP).r with hρ_def
  have hρ0 : 0 < ρ := hr iP
  have hρ1 : ρ < 1 := by
    have eP := T.eq_cornerDisc_of_touches X hP.1 hP.2
    have f := T.same_corner_touch X (ρ := ρ) (ρ' := 1)
      (by rw [T.cornerDisc_one, ← eI, ← eP]; exact tPI)
    have ht0 := T.pos X
    have ht1 := T.lt_one X
    have hq1 : T.t X ^ 2 < 1 := by nlinarith
    have hρle := Disc.radius_le_one (P.inside iP)
    have : T.t X ^ 2 * ρ - 1 < 0 := by nlinarith
    have := (mul_eq_zero.1 f).resolve_left this.ne
    nlinarith
  have hκ1 := one_sub_cos4_pos T X
  -- values of `⟪u_j, ·⟫ + r κ` in the frame of side `k`
  have fr : ∀ {D : Disc}, TouchesSide T D k →
      dot (T.normal j) D.centre + D.r * κ = κ + β * sx T k D.centre := by
    intro D hD
    have := dot_touchPt j hD
    rwa [hκ] at this
  have fP := fr hPk
  have fI := fr (hI k)
  rw [rI, xI, cI] at fI
  have hPj' : dot (T.normal j) (P.disc iP).centre + ρ = 1 := hPj
  have hIP : 0 < β * sx T k (P.disc iP).centre := by
    simp only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at fI
    nlinarith [mul_pos (by linarith : 0 < 1 - ρ) hκ1]
  -- every disc on `k` touching `I` and `P` lies strictly between them
  have key : ∀ z, z ≠ iI → z ≠ iP → TouchesSide T (P.disc z) k → Touches (P.disc z) (P.disc iI) →
      Touches (P.disc z) (P.disc iP) → β * sx T k (P.disc z).centre < β * sx T k (P.disc iP).centre ∧
        0 < β * sx T k (P.disc z).centre := by
    intro z hzI hzP hz tzI tzP
    have fz := fr hz
    have nzP := sx_ne hz hPk (P.noOverlap hzP) (hr z) (hr iP)
    have nzI := sx_ne hz (hI k) (P.noOverlap hzI) (hr z) (hr iI)
    rw [xI] at nzI
    -- not nearer the vertex than `P`: otherwise `I` would be in the cell of `P`
    have h1 : β * sx T k (P.disc z).centre < β * sx T k (P.disc iP).centre := by
      rcases lt_trichotomy (β * sx T k (P.disc z).centre) (β * sx T k (P.disc iP).centre)
        with h | h | h
      · exact h
      · exact absurd (mul_left_cancel₀ hβ h) nzP
      · exfalso
        have hcz := mem_cell_of_side P hr hzP hP.1 hP.2 hkj hz (by rw [fP, fz]; linarith)
        have hcI := Poly.mem_of_touches (cell_covered P hP.1 hP.2) hr (W := (· = iP)) hzP nPI.symm
          hcz tzI
        exact not_touchesSide_of_mem_cell (Disc.radius_le_one (P.inside iP)) (P.inside iI) hcI (hI X)
    -- not beyond `I`: otherwise `I` would stand between `z` and `P`
    refine ⟨h1, ?_⟩
    rcases lt_trichotomy 0 (β * sx T k (P.disc z).centre) with h | h | h
    · exact h
    · exfalso
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact hβ h'
      · exact nzI h'
    · exfalso
      have hbet : (sx T k (P.disc z).centre < sx T k (P.disc iI).centre ∧
            sx T k (P.disc iI).centre < sx T k (P.disc iP).centre) ∨
          (sx T k (P.disc iP).centre < sx T k (P.disc iI).centre ∧
            sx T k (P.disc iI).centre < sx T k (P.disc z).centre) := by
        rw [xI]
        rcases lt_or_gt_of_ne hβ with hb | hb
        · right; constructor
          · nlinarith
          · nlinarith
        · left; constructor
          · nlinarith
          · nlinarith
      obtain ⟨A, -⟩ := middle_kill' P hr hzI.symm nPI.symm hz hPk (hI k) tzP hbet
      exact A j hjk (hI j)
  -- two such discs stand at the same place
  obtain ⟨u1, u2⟩ := key u nuI nuP hu tuI tuP
  obtain ⟨w1, w2⟩ := key w nwI nwP hw twI twP
  have fu1 := ford_eq hu hPk tuP
  have fu2 := ford_eq hu (hI k) tuI
  have fw1 := ford_eq hw hPk twP
  have fw2 := ford_eq hw (hI k) twI
  rw [xI, rI] at fu2 fw2
  have e := gap_core (β := β) (ρ := ρ) (D := -sx T k (P.disc iP).centre)
    (su := sx T k (P.disc u).centre - sx T k (P.disc iP).centre)
    (sw := sx T k (P.disc w).centre - sx T k (P.disc iP).centre) hρ0 hρ1 (by linarith)
    (by linarith) (by linarith) (by linear_combination fu1 - ρ * fu2)
    (by linear_combination fw1 - ρ * fw2)
  have hx : sx T k (P.disc u).centre = sx T k (P.disc w).centre := by linarith
  exact sx_ne hu hw (P.noOverlap huw) (hr u) (hr w) hx

end Kill

end Malfatti
