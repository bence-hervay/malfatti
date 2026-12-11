import Modules.Comparison.Config.Side
import Modules.Comparison.Config.Descartes
import Modules.Comparison.MalfattiChain
import Modules.Comparison.MalfattiGap
import Modules.Comparison.MalfattiInterstice

/-!
# The Malfatti circles plus one disc, in configuration form (types 4.040, 4.041, 4.043)

Three discs `M 0, M 1, M 2`, with `M i` touching the two sides at corner `i`, that touch pairwise are the
Malfatti circles (`eq_malfatti_of_touches`, from `eq_malfattiRadius_of_touch`). A fourth disc `D` is then
pinned down by its contacts, and the comparison theorems of `Modules.Comparison` apply:

* **4.040** (`config4040_lt`): `D` touches the two sides at `X` and `M X`, and does not overlap `M (X + 1)`.
  Then `D` is the next chain disc, `r = x² r_X` (the other solution, `r_X = x² r`, is a larger disc further
  out, and it would overlap `M (X + 1)`).
* **4.041** (`config4041_lt`): `D` stands on side `X + 1` and touches the Malfatti circles of its two corners
  `X` and `X + 2`. In the frame of that side, containment puts `D` between the two (outside them it would be
  smaller than the nearer one and could not reach the other), and Ford's relation bounds `r` by
  `gapRadius T (X + 2)`.
* **4.043** (`config4043_lt`): `D` touches all three. Descartes' theorem (`Modules.Comparison.Config.Descartes`) leaves two
  curvatures `K ± 2 √S`; the smaller one is negative because the numbers `(1 + t_j)(1 + t_k)` satisfy the
  triangle inequalities, so `r = intersticeRadius T`.
-/

namespace Malfatti

open Variational Triangle SideAlg

namespace Config

variable {T : Triangle}

/-- The Malfatti radius as `(1 + tᵢ)² / P`, `P = ∏ (1 + tⱼ)`. -/
lemma malfattiRadius_eq (i : Fin 3) :
    T.malfattiRadius i = (1 + T.t i) ^ 2 / ((1 + T.t 0) * (1 + T.t 1) * (1 + T.t 2)) := by
  have := T.pos 0; have := T.pos 1; have := T.pos 2
  unfold malfattiRadius malfattiRadiusOf
  fin_cases i <;> simp <;> field_simp

/-- **Three pairwise touching corner discs are the Malfatti circles** (contact form). -/
theorem eq_malfatti_of_touches (M : Fin 3 → Disc)
    (hside : ∀ i, TouchesSide T (M i) (i + 1) ∧ TouchesSide T (M i) (i + 2))
    (htouch : ∀ i, Touches (M i) (M (i + 1))) (hin : ∀ i, (M i).Inside T) (hr : ∀ i, 0 ≤ (M i).r) :
    ∀ i, M i = T.cornerDisc i (T.malfattiRadius i) := by
  have hc : ∀ i, M i = T.cornerDisc i (M i).r := fun i =>
    T.eq_cornerDisc_of_touches i (hside i).1 (hside i).2
  have hm := eq_malfattiRadius_of_touch T (fun i => (M i).r) hr (fun i => Disc.radius_le_one (hin i))
    (fun i => by
      show ((T.cornerDisc i (M i).r).x - (T.cornerDisc (i + 1) (M (i + 1)).r).x) ^ 2
        + ((T.cornerDisc i (M i).r).y - (T.cornerDisc (i + 1) (M (i + 1)).r).y) ^ 2
        = ((M i).r + (M (i + 1)).r) ^ 2
      rw [← hc i, ← hc (i + 1)]
      have := htouch i; unfold Touches at this; linarith)
  intro i
  rw [hc i]; exact congrArg _ (hm i)

lemma malfatti_sum_sq (T : Triangle) :
    T.malfattiRadius 0 ^ 2 + T.malfattiRadius 1 ^ 2 + T.malfattiRadius 2 ^ 2 = (malfattiPacking T).area := by
  rw [malfattiPacking_area]; simp [malfattiArea, Triangle.malfattiRadius]

/-- Standard hypotheses: `M i` is a disc at corner `i`, and the three touch pairwise. -/
structure MalfattiTriple (T : Triangle) (M : Fin 3 → Disc) : Prop where
  side : ∀ i, TouchesSide T (M i) (i + 1) ∧ TouchesSide T (M i) (i + 2)
  touch : ∀ i, Touches (M i) (M (i + 1))
  inside : ∀ i, (M i).Inside T
  r_nonneg : ∀ i, 0 ≤ (M i).r

lemma MalfattiTriple.eq {M : Fin 3 → Disc} (h : MalfattiTriple T M) (i : Fin 3) :
    M i = T.cornerDisc i (T.malfattiRadius i) :=
  eq_malfatti_of_touches M h.side h.touch h.inside h.r_nonneg i

lemma MalfattiTriple.r_eq {M : Fin 3 → Disc} (h : MalfattiTriple T M) (i : Fin 3) :
    (M i).r = T.malfattiRadius i := by rw [h.eq i, cornerDisc_r]

lemma MalfattiTriple.sum_sq {M : Fin 3 → Disc} (h : MalfattiTriple T M) :
    (M 0).r ^ 2 + (M 1).r ^ 2 + (M 2).r ^ 2 = (malfattiPacking T).area := by
  rw [h.r_eq, h.r_eq, h.r_eq, malfatti_sum_sq]

/-! ### 4.040: the next chain disc behind a Malfatti circle -/

/-- Two corner discs in adjacent corners do not overlap only if `4 ρ ρ' ≤ d²`,
`d = (1 - ρ) Tᵢ + (1 - ρ') T_{i+1}` (`Tᵢ = 2tᵢ/(1 - tᵢ²)`). -/
lemma noOverlap_next_le (i : Fin 3) {ρ ρ' : ℝ}
    (h : (T.cornerDisc i ρ).NoOverlap (T.cornerDisc (i + 1) ρ')) :
    4 * ρ * ρ' ≤ ((1 - ρ) * (2 * T.t i / (1 - T.t i ^ 2))
      + (1 - ρ') * (2 * T.t (i + 1) / (1 - T.t (i + 1) ^ 2))) ^ 2 := by
  unfold Disc.NoOverlap at h
  rw [T.cornerDisc_dist_sq_next, cornerDisc_r, cornerDisc_r, T.cornerScale_mul_sin4,
    T.cornerScale_mul_sin4] at h
  have e : (1 - ρ) * (2 * T.t i) / (1 - T.t i ^ 2) + (1 - ρ') * (2 * T.t (i + 1)) / (1 - T.t (i + 1) ^ 2)
      = (1 - ρ) * (2 * T.t i / (1 - T.t i ^ 2)) + (1 - ρ') * (2 * T.t (i + 1) / (1 - T.t (i + 1) ^ 2)) := by
    ring
  rw [e] at h
  nlinarith [h]

/-- **Type 4.040 in contact form**: the Malfatti circles and a disc `D` touching the two sides at a corner
`X` and the Malfatti circle there (and not overlapping the next one). -/
theorem config4040_lt {M : Fin 3 → Disc} (hM : MalfattiTriple T M) (X : Fin 3) {D : Disc}
    (hD₁ : TouchesSide T D (X + 1)) (hD₂ : TouchesSide T D (X + 2)) (hDM : Touches D (M X))
    (hDM' : D.NoOverlap (M (X + 1))) (hDin : D.Inside T) (hDr : 0 ≤ D.r) :
    (M 0).r ^ 2 + (M 1).r ^ 2 + (M 2).r ^ 2 + D.r ^ 2 < greedyArea T 4 := by
  have hc := T.eq_cornerDisc_of_touches X hD₁ hD₂
  rw [hM.eq X, hc, touches_cornerDisc_iff] at hDM
  rw [hc, hM.eq (X + 1)] at hDM'
  have hr0 := T.malfattiRadius_pos X
  have hr1 := T.malfattiRadius_pos (X + 1)
  have hD1 := Disc.radius_le_one hDin
  have hchain : D.r = T.t X ^ 2 * T.malfattiRadius X := by
    rcases le_total D.r (T.malfattiRadius X) with hle | hle
    · have h' : ((T.cornerDisc X (T.malfattiRadius X)).x - (T.cornerDisc X D.r).x) ^ 2
          + ((T.cornerDisc X (T.malfattiRadius X)).y - (T.cornerDisc X D.r).y) ^ 2
          = (T.malfattiRadius X + D.r) ^ 2 := by linarith
      exact eq_chain_of_touch_same T X hDr hle h'
    · -- otherwise `D` is a larger disc further out, overlapping `M (X + 1)`
      exfalso
      have hlt : T.malfattiRadius X < D.r := by
        have := eq_chain_of_touch_same T X hr0.le hle hDM
        have ht := T.pos X; have ht1 := T.lt_one X
        have : T.t X ^ 2 < 1 := by nlinarith
        nlinarith
      have hno := noOverlap_next_le X hDM'
      have htm := T.malfatti_touch_next X
      have hA := T.cot_half_pos X
      have hB := T.cot_half_pos (X + 1)
      have hR1 := T.malfattiRadius_le_one (X + 1)
      set A := 2 * T.t X / (1 - T.t X ^ 2)
      set B := 2 * T.t (X + 1) / (1 - T.t (X + 1) ^ 2)
      have hd0 : 0 ≤ (1 - D.r) * A + (1 - T.malfattiRadius (X + 1)) * B := by
        have := mul_nonneg (sub_nonneg.2 hD1) hA.le
        have := mul_nonneg (sub_nonneg.2 hR1) hB.le
        linarith
      have hdd : (1 - D.r) * A + (1 - T.malfattiRadius (X + 1)) * B
          < (1 - T.malfattiRadius X) * A + (1 - T.malfattiRadius (X + 1)) * B := by
        nlinarith
      have := pow_lt_pow_left₀ hdd hd0 (by norm_num : (2 : ℕ) ≠ 0)
      nlinarith
  have hA := hM.sum_sq
  have := malfattiChainArea_lt_greedyArea T X
  rw [malfattiChainArea] at this
  rw [hA, hchain]; exact this

/-! ### 4.041: a disc on a side between two Malfatti circles -/

/-- **Type 4.041 in contact form**: the Malfatti circles and a disc `D` standing on side `X + 1` that touches
the Malfatti circles of the two corners `X`, `X + 2` of that side. -/
theorem config4041_lt {M : Fin 3 → Disc} (hM : MalfattiTriple T M) (X : Fin 3) {D : Disc}
    (hD : TouchesSide T D (X + 1)) (hDX : Touches D (M X)) (hDY : Touches D (M (X + 2)))
    (hDin : D.Inside T) (hDr : 0 ≤ D.r) :
    (M 0).r ^ 2 + (M 1).r ^ 2 + (M 2).r ^ 2 + D.r ^ 2 < greedyArea T 4 := by
  set Y := X + 2 with hY
  have hk : (X + 1 = X + 1 ∧ Y = X + 2) ∨ (X + 1 = X + 2 ∧ Y = X + 1) := Or.inl ⟨rfl, rfl⟩
  have hYX : Y + 1 = X := by rw [hY]; exact fin3_add_two_add_one X
  have hY2 : Y + 2 = X + 1 := by rw [hY]; exact fin3_add_two_add_two X
  -- the two Malfatti circles stand on side `X + 1`
  have hMX : TouchesSide T (M X) (X + 1) := (hM.side X).1
  have hMY : TouchesSide T (M Y) (X + 1) := by rw [← hY2]; exact (hM.side Y).2
  have hXY : Touches (M X) (M Y) := by
    have := hM.touch Y; rw [hYX] at this; exact touches_comm.1 this
  have e1 := (T.touches_iff_side X hD hMX).1 hDX
  have e2 := (T.touches_iff_side X hD hMY).1 hDY
  have e3 := (T.touches_iff_side X hMX hMY).1 hXY
  have inX := T.sidePos_mul_le_of_inside X (Or.inl rfl) hDin hD
  have inY := T.sidePos_mul_le_of_inside Y (other_side hk) hDin hD
  rw [T.sidePos_swap hk] at inY
  rw [hM.eq X, T.sidePos_cornerDisc X (Or.inl rfl), cornerDisc_r] at e1 e3
  rw [hM.eq Y, T.sidePos_cornerDisc_other hk, cornerDisc_r] at e2 e3
  set rX := T.malfattiRadius X
  set rY := T.malfattiRadius Y
  set x := T.t X
  set y := T.t Y
  set s := T.sidePos X (X + 1) D
  have hx0 := T.pos X; have hx1 := T.lt_one X; have hy0 := T.pos Y; have hy1 := T.lt_one Y
  have hrX := T.malfattiRadius_pos X; have hrY := T.malfattiRadius_pos Y
  have hrX1 := T.malfattiRadius_le_one X; have hrY1 := T.malfattiRadius_le_one Y
  have h1x : 0 < 1 - x ^ 2 := by nlinarith
  have h1y : 0 < 1 - y ^ 2 := by nlinarith
  set σa := (1 - rX) * (2 * x) / (1 - x ^ 2) with hσa
  set σb := -((1 - rY) * (2 * y) / (1 - y ^ 2)) with hσb
  have ha : σa * (1 - x ^ 2) = 2 * x * (1 - rX) := by rw [hσa]; field_simp
  have hb : -σb * (1 - y ^ 2) = 2 * y * (1 - rY) := by rw [hσb]; field_simp
  have hσa0 : 0 ≤ σa := by rw [hσa]; apply div_nonneg _ h1x.le; nlinarith
  have hσb0 : σb ≤ 0 := by
    rw [hσb]; apply neg_nonpos.2; apply div_nonneg _ h1y.le; nlinarith
  -- `D` lies between the two Malfatti circles
  have hbet := between_of_touch (by linarith) hrX hrY e1 e2 e3
    (lt_of_beyond hx0 h1x inX ha) (fun h => lt_of_beyond hy0 h1y inY hb (by linarith))
  obtain ⟨hsb, hsa⟩ := hbet
  -- Ford: with `√r_X = (1 + x)/√P`, `√r_Y = (1 + y)/√P`
  set P := (1 + T.t 0) * (1 + T.t 1) * (1 + T.t 2) with hP
  have hP0 : 0 < P := by have := T.pos 0; have := T.pos 1; have := T.pos 2; positivity
  set q := Real.sqrt P
  have hq0 : 0 < q := Real.sqrt_pos.2 hP0
  have hqq : q ^ 2 = P := Real.sq_sqrt hP0.le
  have hrXq : rX = ((1 + x) / q) ^ 2 := by
    show T.malfattiRadius X = ((1 + T.t X) / q) ^ 2
    rw [malfattiRadius_eq, div_pow, hqq]
  have hrYq : rY = ((1 + y) / q) ^ 2 := by
    show T.malfattiRadius Y = ((1 + T.t Y) / q) ^ 2
    rw [malfattiRadius_eq, div_pow, hqq]
  have hf := ford_between (a := (1 + y) / q) (b := (1 + x) / q) (by positivity) (by positivity) hDr hsb hsa
    (by rw [← hrYq]; linarith) (by rw [← hrXq]; nlinarith)
  rw [e3, hrXq, hrYq] at hf
  have hgap : D.r ≤ gapRadius T Y := by
    unfold gapRadius
    rw [hYX, ← hP, le_div_iff₀ (by positivity)]
    have e : 4 * D.r * ((1 + y) / q + (1 + x) / q) ^ 2 = 4 * (D.r * (2 + y + x) ^ 2) / P := by
      rw [← hqq]; field_simp; ring
    have e' : 4 * ((1 + x) / q) ^ 2 * ((1 + y) / q) ^ 2 = 4 * ((1 + y) ^ 2 * (1 + x) ^ 2) / P ^ 2 := by
      rw [← hqq]; field_simp
    rw [e, e', div_le_div_iff₀ hP0 (by positivity)] at hf
    have hf' : (4 * P) * (D.r * (P * (2 + y + x) ^ 2)) ≤ (4 * P) * ((1 + y) ^ 2 * (1 + x) ^ 2) := by
      linear_combination hf
    exact le_of_mul_le_mul_left hf' (by positivity)
  have hG := malfattiGapArea_lt_greedyArea T Y
  rw [malfattiGapArea] at hG
  have hg0 : 0 ≤ gapRadius T Y := hDr.trans hgap
  have := pow_le_pow_left₀ hDr hgap 2
  rw [hM.sum_sq]; linarith

/-! ### 4.043: the disc in the interstice of the Malfatti circles -/

/-- `(A² + B² + C²)² < 4 (A²B² + B²C² + C²A²)` for the sides of a non-degenerate triangle (Heron). -/
lemma heron_lt {A B C : ℝ} (h1 : 0 < B + C - A) (h2 : 0 < C + A - B) (h3 : 0 < A + B - C) :
    (A ^ 2 + B ^ 2 + C ^ 2) ^ 2 < 4 * (A ^ 2 * B ^ 2 + B ^ 2 * C ^ 2 + C ^ 2 * A ^ 2) := by
  have e : 4 * (A ^ 2 * B ^ 2 + B ^ 2 * C ^ 2 + C ^ 2 * A ^ 2) - (A ^ 2 + B ^ 2 + C ^ 2) ^ 2
      = (A + B + C) * (B + C - A) * (C + A - B) * (A + B - C) := by ring
  have : 0 < (A + B + C) * (B + C - A) * (C + A - B) * (A + B - C) := by
    have : 0 < A + B + C := by linarith
    positivity
  linarith

/-- `a (b + c) > b c` for `a, b, c ∈ [1, 2)`. -/
lemma tri_pos {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hb' : b < 2) (hc' : c < 2) :
    0 < a * (b + c) - b * c := by
  have h1 : (b - 1) * (c - 1) < 1 := by
    have : (b - 1) * (c - 1) ≤ (b - 1) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h2 : b + c ≤ a * (b + c) := le_mul_of_one_le_left (by linarith) ha
  have e : b + c - b * c = 1 - (b - 1) * (c - 1) := by ring
  linarith

/-- **Descartes for the Malfatti circles, solved.** With `u₀, u₁, u₂ ∈ [1, 2)`, `P = u₀u₁u₂`, radii
`a = u₀²/P`, `b = u₁²/P`, `c = u₂²/P`, a fourth radius `r ≥ 0` satisfying Descartes' relation has
`r (K + 2P√S) = P` with `K = Σ u_j² u_k²`, `S = Σ uⱼ²`. The other root `P/(K - 2P√S)` is negative, by
`heron_lt` for the numbers `u₁u₂, u₀u₂, u₀u₁`. -/
lemma interstice_alg {u0 u1 u2 a b c r : ℝ} (h0 : 1 ≤ u0) (h1 : 1 ≤ u1) (h2 : 1 ≤ u2) (h0' : u0 < 2)
    (h1' : u1 < 2) (h2' : u2 < 2) (ha : u0 * u1 * u2 * a = u0 ^ 2) (hb : u0 * u1 * u2 * b = u1 ^ 2)
    (hc : u0 * u1 * u2 * c = u2 ^ 2)
    (hdesc : (a * b * c + r * (a * b + b * c + c * a)) ^ 2
      = 2 * ((a * b * c) ^ 2 + r ^ 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2)))
    (hr : 0 ≤ r) :
    r * (u1 ^ 2 * u2 ^ 2 + u0 ^ 2 * u2 ^ 2 + u0 ^ 2 * u1 ^ 2
      + 2 * (u0 * u1 * u2) * Real.sqrt (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)) = u0 * u1 * u2 := by
  set P := u0 * u1 * u2 with hP
  set K := u1 ^ 2 * u2 ^ 2 + u0 ^ 2 * u2 ^ 2 + u0 ^ 2 * u1 ^ 2 with hK
  set S := u0 ^ 2 + u1 ^ 2 + u2 ^ 2 with hS
  have hP0 : 0 < P := by positivity
  -- scale Descartes by `P⁶`: `(P - r K)² = 4 r² P² S`
  have hsc : (P * a * (P * b) * (P * c) + P * r * (P * a * (P * b) + P * b * (P * c) + P * c * (P * a))) ^ 2
      = 2 * ((P * a * (P * b) * (P * c)) ^ 2 + (P * r) ^ 2 * ((P * a) ^ 2 * (P * b) ^ 2
        + (P * b) ^ 2 * (P * c) ^ 2 + (P * c) ^ 2 * (P * a) ^ 2)) := by
    linear_combination P ^ 6 * hdesc
  rw [ha, hb, hc] at hsc
  have key : P ^ 2 * ((P - r * K) ^ 2 - 4 * r ^ 2 * P ^ 2 * S) = 0 := by
    rw [hK, hS]; rw [hP] at hsc ⊢; linear_combination -hsc
  have key' : (P - r * K) ^ 2 = 4 * r ^ 2 * P ^ 2 * S := by
    have := (mul_eq_zero.1 key).resolve_left (by positivity); linarith
  have hS0 : 0 < S := by positivity
  set σ := Real.sqrt S with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hS0
  have hσσ : σ ^ 2 = S := Real.sq_sqrt hS0.le
  have hK0 : 0 < K := by positivity
  -- `K < 2 P σ`
  have hKlt : K < 2 * P * σ := by
    have e12 := tri_pos h0 h1 h2 h1' h2'
    have e02 := tri_pos h1 h0 h2 h0' h2'
    have e01 := tri_pos h2 h0 h1 h0' h1'
    have hh := heron_lt (A := u1 * u2) (B := u0 * u2) (C := u0 * u1) (by linear_combination e12)
      (by linear_combination e02) (by linear_combination e01)
    have e1 : (u1 * u2) ^ 2 + (u0 * u2) ^ 2 + (u0 * u1) ^ 2 = K := by rw [hK]; ring
    have e2 : (u1 * u2) ^ 2 * (u0 * u2) ^ 2 + (u0 * u2) ^ 2 * (u0 * u1) ^ 2 + (u0 * u1) ^ 2 * (u1 * u2) ^ 2
        = P ^ 2 * σ ^ 2 := by rw [hσσ, hP, hS]; ring
    rw [e1, e2] at hh
    have : K ^ 2 < (2 * P * σ) ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ hK0.le (by positivity) (by norm_num)).1 this
  have hfac : (P - r * K - 2 * r * P * σ) * (P - r * K + 2 * r * P * σ) = 0 := by
    linear_combination key' - 4 * r ^ 2 * P ^ 2 * hσσ
  rcases mul_eq_zero.1 hfac with h | h
  · linear_combination -h
  · exfalso
    have h' : r * (K - 2 * P * σ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr (by linarith)
    have e : r * (K - 2 * P * σ) = P := by linear_combination -h
    linarith

/-- **The interstice radius from the contacts**: a disc touching the three Malfatti circles has radius
`intersticeRadius T`. -/
lemma interstice_eq {M : Fin 3 → Disc} (hM : MalfattiTriple T M) {D : Disc} (hD0 : Touches D (M 0))
    (hD1 : Touches D (M 1)) (hD2 : Touches D (M 2)) (hDr : 0 ≤ D.r) :
    D.r = intersticeRadius T := by
  have h01 : Touches (M 0) (M 1) := hM.touch 0
  have h12 : Touches (M 1) (M 2) := hM.touch 1
  have h20 : Touches (M 2) (M 0) := hM.touch 2
  have hdesc := descartes h01 h12 h20 hD0 hD1 hD2
  have ht0 := T.pos 0; have ht1 := T.pos 1; have ht2 := T.pos 2
  have ht0' := T.lt_one 0; have ht1' := T.lt_one 1; have ht2' := T.lt_one 2
  have hr : ∀ i : Fin 3, (1 + T.t 0) * (1 + T.t 1) * (1 + T.t 2) * (M i).r = (1 + T.t i) ^ 2 := fun i => by
    rw [hM.r_eq, malfattiRadius_eq]; field_simp
  have key := interstice_alg (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (hr 0) (hr 1) (hr 2) hdesc hDr
  have hprod : ∏ j, (1 + T.t j) = (1 + T.t 0) * (1 + T.t 1) * (1 + T.t 2) := by
    rw [Fin.prod_univ_three]
  have hsum2 : ∑ j, (1 + T.t j) ^ 2 = (1 + T.t 0) ^ 2 + (1 + T.t 1) ^ 2 + (1 + T.t 2) ^ 2 := by
    rw [Fin.sum_univ_three]
  rw [intersticeRadius, hprod, hsum2, Fin.sum_univ_three]
  set q := Real.sqrt ((1 + T.t 0) ^ 2 + (1 + T.t 1) ^ 2 + (1 + T.t 2) ^ 2)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  rw [eq_div_iff (by positivity)]
  field_simp
  linear_combination key

/-- **Type 4.043 in contact form**: the Malfatti circles and a disc touching all three. -/
theorem config4043_lt {M : Fin 3 → Disc} (hM : MalfattiTriple T M) {D : Disc} (hD0 : Touches D (M 0))
    (hD1 : Touches D (M 1)) (hD2 : Touches D (M 2)) (hDr : 0 ≤ D.r) :
    (M 0).r ^ 2 + (M 1).r ^ 2 + (M 2).r ^ 2 + D.r ^ 2 < greedyArea T 4 := by
  rw [hM.sum_sq, interstice_eq hM hD0 hD1 hD2 hDr]
  exact malfattiIntersticeArea_lt_greedyArea T

end Config

end Malfatti
