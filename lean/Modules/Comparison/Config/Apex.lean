import Modules.Comparison.Config.CornerMalfatti
import Modules.Comparison.Config.ApexCert.Top

/-!
# Type 4.042: three corner discs, two of them kept apart by a disc on their common side

**Configuration.** Corners `X`, `Y = X + 1` (the base) and `Z = X + 2` (the apex). Corner discs `A` at `X`, `B`
at `Y`, `C` at `Z` (each touching the two sides at its corner); `C` touches `A` and `B`; `A` and `B` do not
overlap; a disc `D` stands on the base (side `Z`) and touches `A`, `B` and `C`.
(Contact pattern `0:BC 1:A 2:AC 3:AB / 01,02,03,12,13`: disc 0 is `C`, disc 1 is `D`, discs 2, 3 are `A`, `B`.)

**Theorem** (`config4042_lt`). Such a configuration has area `< greedyArea T 4`. Numerically the relative
margin is at least `6.29 %` (at the angles `(49.4°, 49.4°, 81.2°)`, apex the largest).

**Proof.** With `α, β, γ, ρ` the square roots of the radii and `T(t) = 2t/(1 - t²)`:

1. *Corner discs in adjacent corners* (`cornerDisc_dist_sq_next`): `A` and `C` touch on the side `Y` with
   their touching points `2αγ` apart, so `(1 - α²) T(x) + W = 2αγ`, `W = (1 - γ²) T(z)`; likewise for `B`.
2. *Along the base* (side frames, `Modules.Comparison.Config.Side`): `D` lies between `A` and `B`
   (outside it would be smaller than the nearer one, by containment, yet reach the farther one past
   it, which `A`, `B` not overlapping forbids, `between_apart`), so the touching points are `2αρ` and
   `2βρ` apart: `W = (α + β)(γ - ρ)`, and `D` stands at `s = (α - β)(γ - ρ)`. Non-overlap of `A`, `B`
   is `αβ ≤ ρ(α + β)`.
3. *Across the corner `X`* (`dist_sq_cross_side`): the contact of `C` (on side `X + 1`) and `D` (on side `X + 2`)
   is the equation `E4` of `Apex.Pt.Valid`.
4. The core inequality `Apex.Cert.core` (a kernel-checked branch-and-bound certificate over boxes in
   `(x, y, γ, W)`, `Modules.Comparison.Config.ApexBox`, `Modules.Comparison.Config.ApexCert.*`) gives
   `α⁴ + β⁴ + γ⁴ + ρ⁴ < greedyArea T 4`.
-/

namespace Malfatti

open Variational Triangle SideAlg

namespace SideAlg

/-- **Between two apart discs.** Discs at `σb ≤ 0 ≤ σa` with radii `ρa, ρb ≥ 0` do not overlap; a disc of radius
`r` touching both is between them, provided it would be smaller than the nearer one outside (`hA`, `hB`). -/
lemma between_apart {σa σb s r ρa ρb : ℝ} (hσa : 0 ≤ σa) (hσb : σb ≤ 0) (ha : 0 ≤ ρa) (hb : 0 ≤ ρb)
    (e1 : (s - σa) ^ 2 = 4 * r * ρa) (e2 : (s - σb) ^ 2 = 4 * r * ρb) (hno : 4 * ρa * ρb ≤ (σa - σb) ^ 2)
    (hA : σa < s → r < ρa) (hB : s < σb → r < ρb) : σb ≤ s ∧ s ≤ σa := by
  constructor
  · by_contra h; rw [not_le] at h
    have hr := hB h
    have h1 : σa - σb < σa - s := by linarith
    have h2 : (σa - σb) ^ 2 < (σa - s) ^ 2 := pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
    have h3 : r * ρa ≤ ρb * ρa := mul_le_mul_of_nonneg_right hr.le ha
    nlinarith
  · by_contra h; rw [not_le] at h
    have hr := hA h
    have h1 : σa - σb < s - σb := by linarith
    have h2 : (σa - σb) ^ 2 < (s - σb) ^ 2 := pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
    have h3 : r * ρb ≤ ρa * ρb := mul_le_mul_of_nonneg_right hr.le hb
    nlinarith

end SideAlg

namespace Apex

lemma csR_eq_chainSum (t : ℝ) {n : ℕ} (hn : n ≤ 3) : csR t n = chainSum t n := by
  match n, hn with
  | 0, _ => simp [csR, chainSum_zero]
  | 1, _ => simp [csR, chainSum_one]
  | 2, _ => simp [csR, chainSum_two]
  | 3, _ => simp [csR, chainSum_three]
  | _ + 4, h => omega

/-- The ten greedy candidates bound `greedyArea T 4`, in the coordinates of the corners `X, X + 1, X + 2`. -/
lemma greedy_ge (T : Triangle) (X : Fin 3) (a b c : ℕ) (h : a + b + c = 3) :
    1 + csR (T.t X) a + csR (T.t (X + 1)) b + csR (T.t (X + 2)) c ≤ greedyArea T 4 := by
  rw [csR_eq_chainSum _ (by omega), csR_eq_chainSum _ (by omega), csR_eq_chainSum _ (by omega)]
  fin_cases X
  · simpa using IncircleGapCorner.alloc_le T a b c h
  · have := IncircleGapCorner.alloc_le T c a b (by omega)
    simp only [Fin.isValue] at this ⊢
    have e1 : ((1 : Fin 3) + 1) = 2 := rfl
    have e2 : ((1 : Fin 3) + 2) = 0 := rfl
    simp only [Fin.mk_one, e1, e2]
    linarith
  · have := IncircleGapCorner.alloc_le T b c a (by omega)
    have e1 : ((2 : Fin 3) + 1) = 0 := rfl
    have e2 : ((2 : Fin 3) + 2) = 1 := rfl
    simp only [Fin.reduceFinMk, e1, e2]
    linarith

end Apex

namespace Config

variable {T : Triangle}

open Apex

/-- Square roots of radii. -/
lemma sqrt_facts {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ Real.sqrt a ∧ Real.sqrt a ≤ 1 ∧ Real.sqrt a ^ 2 = a :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 ha1, Real.sq_sqrt ha⟩

/-- `p² = (2 u v)²` with `p, u, v ≥ 0` gives `p = 2uv`. -/
lemma eq_two_mul_of_sq {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : p ^ 2 = 4 * u ^ 2 * v ^ 2) :
    p = 2 * u * v := by
  have : p ^ 2 = (2 * u * v) ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ hp (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 this

/-- Two corner discs in adjacent corners `i`, `i + 1` that touch: their touching points on the common side are
`2 √(ρ ρ')` apart. -/
lemma touch_next (i : Fin 3) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ' : 0 ≤ ρ') (hρ1' : ρ' ≤ 1)
    (h : Touches (T.cornerDisc i ρ) (T.cornerDisc (i + 1) ρ')) :
    (1 - ρ) * cot2 (T.t i) + (1 - ρ') * cot2 (T.t (i + 1)) = 2 * Real.sqrt ρ * Real.sqrt ρ' := by
  unfold Touches at h
  rw [T.cornerDisc_dist_sq_next, cornerDisc_r, cornerDisc_r, T.cornerScale_mul_sin4,
    T.cornerScale_mul_sin4] at h
  have e : (1 - ρ) * (2 * T.t i) / (1 - T.t i ^ 2) + (1 - ρ') * (2 * T.t (i + 1)) / (1 - T.t (i + 1) ^ 2)
      = (1 - ρ) * cot2 (T.t i) + (1 - ρ') * cot2 (T.t (i + 1)) := by unfold cot2; ring
  rw [e] at h
  have h0 : 0 ≤ (1 - ρ) * cot2 (T.t i) + (1 - ρ') * cot2 (T.t (i + 1)) := by
    have h1 := mul_nonneg (sub_nonneg.2 hρ1) (cot2_pos (T.pos i) (T.lt_one i)).le
    have h2 := mul_nonneg (sub_nonneg.2 hρ1') (cot2_pos (T.pos (i + 1)) (T.lt_one (i + 1))).le
    linarith
  apply eq_two_mul_of_sq h0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hρ, Real.sq_sqrt hρ']
  nlinarith [h]

lemma one_sub_sq_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 0 < 1 - t ^ 2 := by nlinarith

lemma one_sub_sq_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ 1 - t ^ 2 := by nlinarith

lemma cot2_eq (t : ℝ) (ρ : ℝ) : (1 - ρ) * (2 * t) / (1 - t ^ 2) = (1 - ρ) * cot2 t := by
  unfold cot2; ring

/-- **Type 4.042 in contact form.** Corner discs `A` at `X`, `B` at `X + 1`, `C` at `X + 2`; `C` touches `A`
and `B`; `A` and `B` do not overlap; `D` stands on side `X + 2` and touches `A`, `B` and `C`. -/
theorem config4042_lt (X : Fin 3) {A B C D : Disc}
    (hA₁ : TouchesSide T A (X + 1)) (hA₂ : TouchesSide T A (X + 2))
    (hB₁ : TouchesSide T B (X + 2)) (hB₂ : TouchesSide T B X)
    (hC₁ : TouchesSide T C X) (hC₂ : TouchesSide T C (X + 1))
    (hD : TouchesSide T D (X + 2))
    (hCA : Touches C A) (hCB : Touches C B)
    (hDA : Touches D A) (hDB : Touches D B) (hDC : Touches D C) (hAB : A.NoOverlap B)
    (hAin : A.Inside T) (hBin : B.Inside T) (hCin : C.Inside T) (hDin : D.Inside T)
    (hAr : 0 ≤ A.r) (hBr : 0 ≤ B.r) (hCr : 0 ≤ C.r) (hDr : 0 ≤ D.r) :
    A.r ^ 2 + B.r ^ 2 + C.r ^ 2 + D.r ^ 2 < greedyArea T 4 := by
  -- the corner discs
  have hcA : A = T.cornerDisc X A.r := T.eq_cornerDisc_of_touches X hA₁ hA₂
  have hcB : B = T.cornerDisc (X + 1) B.r := by
    apply T.eq_cornerDisc_of_touches (X + 1)
    · rw [fin3_add_one_add_one]; exact hB₁
    · rw [fin3_add_one_add_two]; exact hB₂
  have hcC : C = T.cornerDisc (X + 2) C.r := by
    apply T.eq_cornerDisc_of_touches (X + 2)
    · rw [fin3_add_two_add_one]; exact hC₁
    · rw [fin3_add_two_add_two]; exact hC₂
  have hA1 := Disc.radius_le_one hAin
  have hB1 := Disc.radius_le_one hBin
  have hC1 := Disc.radius_le_one hCin
  have hD1 := Disc.radius_le_one hDin
  set x := T.t X with hx
  set y := T.t (X + 1) with hy
  set z := T.t (X + 2) with hz
  have hx0 := T.pos X; have hx1 := T.lt_one X
  have hy0 := T.pos (X + 1); have hy1 := T.lt_one (X + 1)
  have hz0 := T.pos (X + 2); have hz1 := T.lt_one (X + 2)
  obtain ⟨hα0, hα1, hαα⟩ := sqrt_facts hAr hA1
  obtain ⟨hβ0, hβ1, hββ⟩ := sqrt_facts hBr hB1
  obtain ⟨hγ0, hγ1, hγγ⟩ := sqrt_facts hCr hC1
  obtain ⟨hρ0, hρ1, hρρ⟩ := sqrt_facts hDr hD1
  set α := Real.sqrt A.r
  set β := Real.sqrt B.r
  set γ := Real.sqrt C.r
  set ρ := Real.sqrt D.r
  set W := (1 - γ ^ 2) * cot2 z with hW
  -- 1. the apex disc touches the base discs
  have E1 : (1 - α ^ 2) * cot2 x + W = 2 * α * γ := by
    have h := touch_next (X + 2) hCr hC1 hAr hA1 (by
      rw [fin3_add_two_add_one, ← hcC, ← hcA]; exact hCA)
    rw [fin3_add_two_add_one] at h
    rw [hW, hαα, hγγ]; linarith
  have E2 : (1 - β ^ 2) * cot2 y + W = 2 * β * γ := by
    have h := touch_next (X + 1) hBr hB1 hCr hC1 (by
      rw [fin3_add_one_add_one, ← hcC, ← hcB]; exact touches_comm.1 hCB)
    rw [fin3_add_one_add_one] at h
    rw [hW, hββ, hγγ]; linarith
  -- 2. along the base
  have hk : (X + 2 = X + 1 ∧ X + 1 = X + 2) ∨ (X + 2 = X + 2 ∧ X + 1 = X + 1) := Or.inr ⟨rfl, rfl⟩
  have sA : T.sidePos X (X + 2) A = (1 - α ^ 2) * cot2 x := by
    rw [hcA, T.sidePos_cornerDisc X (Or.inr rfl), cot2_eq, hαα]
  have sB : T.sidePos X (X + 2) B = -((1 - β ^ 2) * cot2 y) := by
    rw [hcB, T.sidePos_cornerDisc_other hk, cot2_eq, hββ]
  have e1 := (T.touches_iff_side X hD hA₂).1 hDA
  have e2 := (T.touches_iff_side X hD hB₁).1 hDB
  have hno := (T.noOverlap_iff_side X hA₂ hB₁).1 hAB
  rw [sA] at e1 hno
  rw [sB] at e2 hno
  set s := T.sidePos X (X + 2) D with hs
  have inX := T.sidePos_mul_le_of_inside X (Or.inr rfl) hDin hD
  have inY := T.sidePos_mul_le_of_inside (X + 1) (k := X + 2) (Or.inl (fin3_add_one_add_one X).symm)
    hDin hD
  rw [T.sidePos_swap hk] at inY
  have h1x : 0 < 1 - x ^ 2 := one_sub_sq_pos hx0.le hx1
  have h1y : 0 < 1 - y ^ 2 := one_sub_sq_pos hy0.le hy1
  have hTx := cot2_pos hx0 hx1
  have hTy := cot2_pos hy0 hy1
  have hσa : (1 - α ^ 2) * cot2 x * (1 - x ^ 2) = 2 * x * (1 - A.r) := by
    rw [hαα]; unfold cot2; field_simp
  have hσb : -(-((1 - β ^ 2) * cot2 y)) * (1 - y ^ 2) = 2 * y * (1 - B.r) := by
    rw [hββ]; unfold cot2; field_simp
  have hσa0 : 0 ≤ (1 - α ^ 2) * cot2 x := mul_nonneg (one_sub_sq_nonneg hα0 hα1) hTx.le
  have hσb0 : -((1 - β ^ 2) * cot2 y) ≤ 0 := by
    have := mul_nonneg (one_sub_sq_nonneg hβ0 hβ1) hTy.le; linarith
  obtain ⟨hsb, hsa⟩ := between_apart hσa0 hσb0 hAr hBr e1 e2 hno
    (lt_of_beyond hx0 h1x inX hσa)
    (fun h => lt_of_beyond hy0 h1y inY hσb (by linarith))
  -- the touching points on the base are `2αρ` and `2βρ` apart from `D`'s
  have dA : (1 - α ^ 2) * cot2 x - s = 2 * α * ρ := by
    apply eq_two_mul_of_sq (by linarith) hα0 hρ0
    linear_combination e1 - 4 * D.r * hαα - 4 * α ^ 2 * hρρ
  have dB : s + (1 - β ^ 2) * cot2 y = 2 * β * ρ := by
    apply eq_two_mul_of_sq (by linarith) hβ0 hρ0
    linear_combination e2 - 4 * D.r * hββ - 4 * β ^ 2 * hρρ
  have E3 : W = (α + β) * (γ - ρ) := by linarith
  have hsv : s = (α - β) * (γ - ρ) := by linarith
  have NO : α * β ≤ ρ * (α + β) := by
    have h' : (2 * α * β) ^ 2 ≤ (2 * ρ * (α + β)) ^ 2 := by
      have : (1 - α ^ 2) * cot2 x - -((1 - β ^ 2) * cot2 y) = 2 * ρ * (α + β) := by linarith
      rw [this, ← hαα, ← hββ] at hno
      have e : (2 * α * β) ^ 2 = 4 * α ^ 2 * β ^ 2 := by ring
      rw [e]; exact hno
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 h'
    linarith
  -- 3. the apex disc touches `D` across the corner `X`
  have E4 : (1 - γ ^ 2 - (1 - ρ ^ 2) * cos4 x - (α - β) * (γ - ρ) * sin4 x) ^ 2
      + (-W - (1 - ρ ^ 2) * sin4 x + (α - β) * (γ - ρ) * cos4 x) ^ 2 = (γ ^ 2 + ρ ^ 2) ^ 2 := by
    have hd := T.dist_sq_cross_side X hC₂ hD
    have hk' : (X + 1 = X + 1 ∧ X + 2 = X + 2) ∨ (X + 1 = X + 2 ∧ X + 2 = X + 1) := Or.inl ⟨rfl, rfl⟩
    have sC : T.sidePos X (X + 1) C = -W := by
      rw [hcC, T.sidePos_cornerDisc_other hk', cot2_eq, hW, hγγ]
    rw [sC, ← hs, hsv, ← hx] at hd
    unfold Touches at hDC
    have key : (D.r + C.r) ^ 2 = (1 - C.r - (1 - D.r) * cos4 x - (α - β) * (γ - ρ) * sin4 x) ^ 2
        + (-W - (1 - D.r) * sin4 x + (α - β) * (γ - ρ) * cos4 x) ^ 2 := by
      rw [hDC, ← hd]; ring
    rw [← hγγ, ← hρρ] at key
    linear_combination -key
  -- 4. the core inequality
  have hv : Pt.Valid ⟨x, y, z, α, β, γ, ρ, W, greedyArea T 4⟩ :=
    { x_pos := hx0, x_lt := hx1, y_pos := hy0, y_lt := hy1, z_pos := hz0, z_lt := hz1
      rel := T.angle_sum_rotate X
      α_nonneg := hα0, α_le := hα1, β_nonneg := hβ0, β_le := hβ1
      γ_nonneg := hγ0, γ_le := hγ1, ρ_nonneg := hρ0, ρ_le := hρ1
      hW := rfl, E1 := E1, E2 := E2, E3 := E3, E4 := E4, NO := NO
      G_ge := greedy_ge T X }
  have h := Cert.core _ hv
  unfold Pt.Goal at h
  simp only at h
  rw [← hαα, ← hββ, ← hγγ, ← hρρ]
  have e : (α ^ 2) ^ 2 + (β ^ 2) ^ 2 + (γ ^ 2) ^ 2 + (ρ ^ 2) ^ 2 = α ^ 4 + β ^ 4 + γ ^ 4 + ρ ^ 4 := by ring
  rw [e]; exact h

end Config

end Malfatti
