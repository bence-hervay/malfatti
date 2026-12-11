import Modules.Comparison.Config.Side
import Modules.Comparison.StackedIncircle

/-!
# The stacked incircle types in configuration form (four discs)

The comparison theorems `gapPair_lt_greedyArea`, `chainGap_lt_greedyArea` and
`incircleGapCorner_lt_greedyArea` bound closed-form areas. Here the radii are *derived from the contacts* of
an actual configuration of discs, so that the contact types 4.001, 4.002, 4.004 – 4.008 and 4.010 are excluded
for every four discs realising their contact graph.

Notation: `I` touches the three sides, so it is the incircle (`eq_incircle_of_touches_all`). `P` touches the
two sides at a corner `X` and `I`, so it is the first chain disc, radius `x²` (`eq_chain_one`; `x = t_X`).
A disc `Q` standing on a side `k` through `X` and touching `I` and `P` is the gap disc, radius
`g = x²/(1+x)²` at position `2x/(1+x)` (`gap_disc`). Every remaining disc is placed in the frame of side `k`
(`Modules.Comparison.Config.Side`) and bounded by `g`:

| type | contact pattern | fourth disc | bound |
|---|---|---|---|
| 4.001 | `0:AB 1:A 2:ABC 3:A / 01,02,03,12,13` | on side, touching `P` and `Q` | `s = 4x/(2+x)`, between `I` and `P` |
| 4.002 | `0:AB 1:AB 2:A 3:ABC / 01,02,03,12` | on side, touching `P`, `P₂` | Ford between `P`, `P₂`: `r ≤ x⁴/(1+x)²` |
| 4.004 | `0:AB 1:ABC 2:A 3:AB / 01,02,03,12` | `Q` (with `P₂`) | `r = g` |
| 4.005 | `0:ABC 1:A 2:AB 3:A / 01,02,03,12,13` | on side, touching `I` and `Q` | between `I` and `P` |
| 4.006 | `0:ABC 1:AB 2:A 3:- / 01,02,03,12,13,23` | touching `I`, `P`, `Q` | `r = x²/(4(1+x+x²))` |
| 4.007 | `0:ABC 1:AB 2:B 3:A / 01,02,03,12,13` | the second gap disc | `r = g` |
| 4.008, 4.010 | `0:ABC 1:AC 2:A 3:AB / 01,02,03,12` (`2:C` for 4.010) | first chain disc at `Y ≠ X` | `r = y²` |

`P₂` (4.002, 4.004) touches the two sides at `X` and `P` and does not overlap `I`, so it is the second chain
disc, radius `x⁴` (`eq_chain_two`).
-/

namespace Malfatti

open Variational Triangle SideAlg

namespace Config

variable {T : Triangle}

/-- The gap disc radius. -/
lemma gap_radius (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) {Q : Disc}
    (hQ : TouchesSide T Q k) (hQI : Touches Q incircle) (hQP : Touches Q (T.cornerDisc X (T.t X ^ 2)))
    (hin : Q.Inside T) : Q.r = T.t X ^ 2 / (1 + T.t X) ^ 2 := by
  have h := (T.gap_disc X hk hQ hQI hQP hin).2
  have := T.pos X
  rw [eq_div_iff (by positivity)]; exact h

lemma gap_nonneg (X : Fin 3) : 0 ≤ T.t X ^ 2 / (1 + T.t X) ^ 2 := by
  have := T.pos X; positivity

/-! ### Two discs in the gap regions next to the first chain disc -/

/-- **Type 4.007**: the incircle, the first chain disc of `X` and the two gap discs next to it. -/
theorem config4007_lt (X : Fin 3) {I P Q Q' : Disc} (hI : ∀ k, TouchesSide T I k)
    (hP₁ : TouchesSide T P (X + 1)) (hP₂ : TouchesSide T P (X + 2)) (hPI : Touches P I)
    (hQ : TouchesSide T Q (X + 1)) (hQI : Touches Q I) (hQP : Touches Q P)
    (hQ' : TouchesSide T Q' (X + 2)) (hQ'I : Touches Q' I) (hQ'P : Touches Q' P)
    (hPin : P.Inside T) (hPr : 0 ≤ P.r) (hQin : Q.Inside T) (hQ'in : Q'.Inside T) :
    I.r ^ 2 + P.r ^ 2 + Q.r ^ 2 + Q'.r ^ 2 < greedyArea T 4 := by
  obtain rfl := T.eq_incircle_of_touches_all hI
  obtain rfl := T.eq_chain_one X hP₁ hP₂ hPI hPin hPr
  have hq := gap_radius X (Or.inl rfl) hQ hQI hQP hQin
  have hq' := gap_radius X (Or.inr rfl) hQ' hQ'I hQ'P hQ'in
  have := gapPair_lt_greedyArea T X (d := Q'.r) (by rw [hq']; exact gap_nonneg X) hq'.le
  rw [hq]; simp only [incircle, cornerDisc_r]
  convert this using 2; ring

/-- **Type 4.001**: incircle, first chain disc `P` of `X`, the gap disc `Q` on side `k` and a disc `D` standing
on side `k` that touches `P` and `Q` (the cusp disc on the `P` side). -/
theorem config4001_lt (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) {I P Q D : Disc}
    (hI : ∀ k, TouchesSide T I k)
    (hP₁ : TouchesSide T P (X + 1)) (hP₂ : TouchesSide T P (X + 2)) (hPI : Touches P I)
    (hQ : TouchesSide T Q k) (hQI : Touches Q I) (hQP : Touches Q P)
    (hD : TouchesSide T D k) (hDP : Touches D P) (hDQ : Touches D Q) (hDI : D.NoOverlap I)
    (hPin : P.Inside T) (hPr : 0 ≤ P.r) (hQin : Q.Inside T) (hDr : 0 ≤ D.r) :
    I.r ^ 2 + P.r ^ 2 + Q.r ^ 2 + D.r ^ 2 < greedyArea T 4 := by
  obtain rfl := T.eq_incircle_of_touches_all hI
  obtain rfl := T.eq_chain_one X hP₁ hP₂ hPI hPin hPr
  have hx0 := T.pos X
  have hgap := T.gap_disc X hk hQ hQI hQP hQin
  have hq := gap_radius X hk hQ hQI hQP hQin
  -- the frame of side `k`
  have hPs : TouchesSide T (T.cornerDisc X (T.t X ^ 2)) k := T.touchesSide_cornerDisc X hk _
  have e1 := (T.touches_iff_side X hD hQ).1 hDQ
  have e2 := (T.touches_iff_side X hD hPs).1 hDP
  have e3 := (T.noOverlap_iff_side X hD (T.touchesSide_incircle k)).1 hDI
  rw [T.sidePos_chain_one X hk, cornerDisc_r] at e2
  rw [sidePos_incircle] at e3
  simp only [incircle, mul_one] at e3
  set x := T.t X
  set s := T.sidePos X k D
  set sQ := T.sidePos X k Q
  -- `((1+x) s - 2x)² = (s - 2x)²`, so `s = 0` or `(2 + x) s = 4x`
  have e4 : ((1 + x) * s - 2 * x) ^ 2 = (s - 2 * x) ^ 2 := by
    have : ((1 + x) * s - 2 * x) = (1 + x) * (s - sQ) := by linear_combination hgap.1
    rw [this, mul_pow, e1, e2]; linear_combination 4 * D.r * hgap.2
  have e5 : x * s * ((2 + x) * s - 4 * x) = 0 := by linear_combination e4
  have hs : (2 + x) * s = 4 * x := by
    rcases mul_eq_zero.1 e5 with h | h
    · -- `s = 0`: then `D` would be the incircle
      have hs0 : s = 0 := (mul_eq_zero.1 h).resolve_left hx0.ne'
      rw [hs0] at e2 e3
      have : D.r = 1 := by nlinarith
      nlinarith
    · linarith
  have hs0 : 0 ≤ s := by nlinarith
  have hs1 : s ≤ 2 * x := by nlinarith
  have hd := le_gap_of_between hx0 hDr hs0 hs1 (by linarith) (by nlinarith)
  have := gapPair_lt_greedyArea T X hDr hd
  rw [hq]; simp only [incircle, cornerDisc_r]
  convert this using 2; ring

/-- **Type 4.005**: incircle, first chain disc `P` of `X`, the gap disc `Q` on side `k` and a disc `D` standing
on side `k` that touches `I` and `Q` (the cusp disc on the incircle side). -/
theorem config4005_lt (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) {I P Q D : Disc}
    (hI : ∀ k, TouchesSide T I k)
    (hP₁ : TouchesSide T P (X + 1)) (hP₂ : TouchesSide T P (X + 2)) (hPI : Touches P I)
    (hQ : TouchesSide T Q k) (hQI : Touches Q I) (hQP : Touches Q P)
    (hD : TouchesSide T D k) (hDI : Touches D I) (hDQ : Touches D Q) (hDP : D.NoOverlap P)
    (hPin : P.Inside T) (hPr : 0 ≤ P.r) (hQin : Q.Inside T) (hDin : D.Inside T) (hDr : 0 ≤ D.r) :
    I.r ^ 2 + P.r ^ 2 + Q.r ^ 2 + D.r ^ 2 < greedyArea T 4 := by
  obtain rfl := T.eq_incircle_of_touches_all hI
  obtain rfl := T.eq_chain_one X hP₁ hP₂ hPI hPin hPr
  have hx0 := T.pos X
  have hx1 := T.lt_one X
  have hgap := T.gap_disc X hk hQ hQI hQP hQin
  have hq := gap_radius X hk hQ hQI hQP hQin
  have hPs : TouchesSide T (T.cornerDisc X (T.t X ^ 2)) k := T.touchesSide_cornerDisc X hk _
  have e1 := (T.touches_iff_side X hD hQ).1 hDQ
  have e2 := (T.touches_iff_side X hD (T.touchesSide_incircle k)).1 hDI
  have e3 := (T.noOverlap_iff_side X hD hPs).1 hDP
  have hin := T.sidePos_mul_le_of_inside X hk hDin hD
  rw [T.sidePos_chain_one X hk, cornerDisc_r] at e3
  rw [sidePos_incircle] at e2
  simp only [incircle, mul_one, sub_zero] at e2
  set x := T.t X
  set s := T.sidePos X k D
  set sQ := T.sidePos X k Q
  have hsQ : 0 < sQ := by nlinarith
  have hrQ1 : Q.r < 1 := by nlinarith
  have hrQ0 : 0 ≤ Q.r := by nlinarith
  -- `s ≥ 0`: on the other side of `I` the disc could not reach `Q`
  have hs0 : 0 ≤ s := by
    by_contra h; rw [not_le] at h
    have : s ^ 2 < (s - sQ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hrQ1.le (by positivity : (0 : ℝ) ≤ 4 * D.r)]
  -- `s ≤ 2x`: containment, with `r = s²/4`
  have hs1 : s ≤ 2 * x := by
    by_contra h; rw [not_le] at h
    nlinarith
  have hd := le_gap_of_between hx0 hDr hs0 hs1 (by linarith) (by nlinarith)
  have := gapPair_lt_greedyArea T X hDr hd
  rw [hq]; simp only [incircle, cornerDisc_r]
  convert this using 2; ring

/-- **Type 4.006**: incircle, first chain disc `P` of `X`, the gap disc `Q` on side `k` and a disc `D` touching
`I`, `P` and `Q` (the interstice disc). It has radius `x² / (4 (1 + x + x²))`. -/
theorem config4006_lt (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) {I P Q D : Disc}
    (hI : ∀ k, TouchesSide T I k)
    (hP₁ : TouchesSide T P (X + 1)) (hP₂ : TouchesSide T P (X + 2)) (hPI : Touches P I)
    (hQ : TouchesSide T Q k) (hQI : Touches Q I) (hQP : Touches Q P)
    (hDI : Touches D I) (hDP : Touches D P) (hDQ : Touches D Q)
    (hPin : P.Inside T) (hPr : 0 ≤ P.r) (hQin : Q.Inside T) :
    I.r ^ 2 + P.r ^ 2 + Q.r ^ 2 + D.r ^ 2 < greedyArea T 4 := by
  obtain rfl := T.eq_incircle_of_touches_all hI
  obtain rfl := T.eq_chain_one X hP₁ hP₂ hPI hPin hPr
  have hx0 := T.pos X
  have hgap := T.gap_disc X hk hQ hQI hQP hQin
  have hq := gap_radius X hk hQ hQI hQP hQin
  have hPs : TouchesSide T (T.cornerDisc X (T.t X ^ 2)) k := T.touchesSide_cornerDisc X hk _
  -- the frame of side `k`: `a = ⟪u_k, c_D⟫`, `s` the position of `D`
  have dI := T.dist_sq_side X k D incircle
  have dP := T.dist_sq_side X k D (T.cornerDisc X (T.t X ^ 2))
  have dQ := T.dist_sq_side X k D Q
  unfold Touches at hDI hDP hDQ
  unfold TouchesSide at hPs hQ
  rw [show dot (T.normal k) (T.cornerDisc X (T.t X ^ 2)).centre = 1 - T.t X ^ 2 by
    rw [cornerDisc_r] at hPs; linarith, T.sidePos_chain_one X hk] at dP
  rw [show dot (T.normal k) Q.centre = 1 - Q.r by linarith] at dQ
  rw [sidePos_incircle, show dot (T.normal k) incircle.centre = 0 by
    simp [incircle, dot, Disc.centre]] at dI
  rw [← hDI] at dI; rw [← hDP] at dP; rw [← hDQ] at dQ
  simp only [incircle, cornerDisc_r] at dI dP
  set x := T.t X
  set s := T.sidePos X k D
  set sQ := T.sidePos X k Q
  set a := dot (T.normal k) D.centre
  -- two linear equations for `B = r + 1 - a` and `s`
  have l1 : (1 - x ^ 2) * (D.r + 1 - a) = 2 * x * s - 2 * x ^ 2 := by linear_combination (dI - dP) / 2
  have l2 : (1 - Q.r) * (D.r + 1 - a) = sQ * s - sQ ^ 2 / 2 := by linear_combination (dI - dQ) / 2
  have l3 : 2 * (D.r + 1 - a) * (D.r + 1) = s ^ 2 + (D.r + 1 - a) ^ 2 := by linear_combination dI
  generalize D.r + 1 - a = B at l1 l2 l3
  have l2' : (1 + 2 * x) * B = 2 * x * (1 + x) * s - 2 * x ^ 2 := by
    linear_combination (1 + x) ^ 2 * l2 + B * hgap.2 + (s * (1 + x) - (sQ * (1 + x) + 2 * x) / 2) * hgap.1
  have hB : B * (1 + x + x ^ 2) = 2 * x ^ 2 := by
    have : x * (B * (1 + x + x ^ 2) - 2 * x ^ 2) = 0 := by linear_combination l2' - (1 + x) * l1
    have := (mul_eq_zero.1 this).resolve_left hx0.ne'
    linarith
  have hs : s * (1 + x + x ^ 2) = x * (2 + x) := by
    have : x * (s * (1 + x + x ^ 2) - x * (2 + x)) = 0 := by
      linear_combination -(1 + x + x ^ 2) * l1 / 2 + (1 - x ^ 2) * hB / 2
    have := (mul_eq_zero.1 this).resolve_left hx0.ne'
    linarith
  -- the incircle contact `2 B (r + 1) = s² + B²` gives `4 r (1 + x + x²) = x²`
  have hr : x ^ 2 * (4 * D.r * (1 + x + x ^ 2) - x ^ 2) = 0 := by
    linear_combination (1 + x + x ^ 2) ^ 2 * l3 - (2 * (D.r + 1) * (1 + x + x ^ 2) - B * (1 + x + x ^ 2)
      - 2 * x ^ 2) * hB + (s * (1 + x + x ^ 2) + x * (2 + x)) * hs
  have hr' : 4 * D.r * (1 + x + x ^ 2) = x ^ 2 :=
    by have := (mul_eq_zero.1 hr).resolve_left (by positivity); linarith
  have hQd : 0 < 1 + x + x ^ 2 := by positivity
  have hrD : D.r = x ^ 2 / (4 * (1 + x + x ^ 2)) := by
    rw [eq_div_iff (by positivity)]; linear_combination hr'
  have hd0 : 0 ≤ D.r := by rw [hrD]; positivity
  have hd : D.r ≤ x ^ 2 / (1 + x) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : 0 ≤ D.r * (3 + 2 * x + 3 * x ^ 2) := mul_nonneg hd0 (by positivity)
    nlinarith [hr', h3]
  have := gapPair_lt_greedyArea T X hd0 hd
  rw [hq]; simp only [incircle, cornerDisc_r]
  convert this using 2; ring

/-! ### Two chain discs and a gap disc -/

/-- **Type 4.004**: incircle, the first two chain discs `P`, `P₂` of `X` and the gap disc `Q` between `I` and
`P` on a side through `X`. -/
theorem config4004_lt (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) {I P P₂ Q : Disc}
    (hI : ∀ k, TouchesSide T I k)
    (hP₁ : TouchesSide T P (X + 1)) (hP₂ : TouchesSide T P (X + 2)) (hPI : Touches P I)
    (hR₁ : TouchesSide T P₂ (X + 1)) (hR₂ : TouchesSide T P₂ (X + 2)) (hRP : Touches P₂ P)
    (hRI : P₂.NoOverlap I)
    (hQ : TouchesSide T Q k) (hQI : Touches Q I) (hQP : Touches Q P)
    (hPin : P.Inside T) (hPr : 0 ≤ P.r) (hRr : 0 ≤ P₂.r) (hQin : Q.Inside T) :
    I.r ^ 2 + P.r ^ 2 + P₂.r ^ 2 + Q.r ^ 2 < greedyArea T 4 := by
  obtain rfl := T.eq_incircle_of_touches_all hI
  obtain rfl := T.eq_chain_one X hP₁ hP₂ hPI hPin hPr
  obtain rfl := T.eq_chain_two X hR₁ hR₂ hRP hRI hRr
  have hq := gap_radius X hk hQ hQI hQP hQin
  have := chainGap_lt_greedyArea T X (d := Q.r) (by rw [hq]; exact gap_nonneg X) hq.le
  simp only [incircle, cornerDisc_r]
  convert this using 2; ring

/-- **Type 4.002**: incircle, the first two chain discs `P`, `P₂` of `X` and a disc `D` standing on a side
through `X` that touches `P` and `P₂` (the gap disc between them, radius `x² g`). -/
theorem config4002_lt (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) {I P P₂ D : Disc}
    (hI : ∀ k, TouchesSide T I k)
    (hP₁ : TouchesSide T P (X + 1)) (hP₂ : TouchesSide T P (X + 2)) (hPI : Touches P I)
    (hR₁ : TouchesSide T P₂ (X + 1)) (hR₂ : TouchesSide T P₂ (X + 2)) (hRP : Touches P₂ P)
    (hRI : P₂.NoOverlap I)
    (hD : TouchesSide T D k) (hDP : Touches D P) (hDR : Touches D P₂)
    (hPin : P.Inside T) (hPr : 0 ≤ P.r) (hRr : 0 ≤ P₂.r) (hDin : D.Inside T) (hDr : 0 ≤ D.r) :
    I.r ^ 2 + P.r ^ 2 + P₂.r ^ 2 + D.r ^ 2 < greedyArea T 4 := by
  obtain rfl := T.eq_incircle_of_touches_all hI
  obtain rfl := T.eq_chain_one X hP₁ hP₂ hPI hPin hPr
  obtain rfl := T.eq_chain_two X hR₁ hR₂ hRP hRI hRr
  have hx0 := T.pos X
  have hx1 := T.lt_one X
  have e1 := (T.touches_iff_side X hD (T.touchesSide_cornerDisc X hk _)).1 hDP
  have e2 := (T.touches_iff_side X hD (T.touchesSide_cornerDisc X hk _)).1 hDR
  have hin := T.sidePos_mul_le_of_inside X hk hDin hD
  rw [T.sidePos_chain_one X hk, cornerDisc_r] at e1
  rw [T.sidePos_cornerDisc X hk, cornerDisc_r] at e2
  set x := T.t X
  set s := T.sidePos X k D
  have h1x : 0 < 1 - x ^ 2 := by nlinarith
  have hP2pos : (1 - x ^ 4) * (2 * x) / (1 - x ^ 2) = 2 * x + 2 * x ^ 3 := by
    rw [div_eq_iff h1x.ne']; ring
  rw [hP2pos] at e2
  -- `x s = 2x² + x⁴ + r (1 - x²)`
  have hs : x ^ 2 * (x * s - 2 * x ^ 2 - x ^ 4 - D.r * (1 - x ^ 2)) = 0 := by
    linear_combination (e1 - e2) / 4
  have hs' := (mul_eq_zero.1 hs).resolve_left (by positivity)
  have hsl : 2 * x ≤ s := by nlinarith [pow_pos hx0 4]
  -- beyond `P₂` the disc would have to be smaller than `x⁴` and larger than `x⁴/(1 - x²)`
  have hsu : s ≤ 2 * x + 2 * x ^ 3 := by
    by_contra h; rw [not_le] at h
    have a1 : D.r < x ^ 4 := by nlinarith
    have a2 : x ^ 4 < D.r * (1 - x ^ 2) := by nlinarith
    nlinarith
  have hf := ford_between (a := x) (b := x ^ 2) hx0.le (by positivity) hDr hsl hsu (by nlinarith)
    (by nlinarith)
  have hd : D.r ≤ x ^ 2 / (1 + x) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have e : (2 * x + 2 * x ^ 3 - 2 * x) ^ 2 = 4 * x ^ 2 * (x ^ 2) ^ 2 := by ring
    have e' : 4 * D.r * (x + x ^ 2) ^ 2 = 4 * x ^ 2 * (D.r * (1 + x) ^ 2) := by ring
    rw [e, e'] at hf
    have : D.r * (1 + x) ^ 2 ≤ (x ^ 2) ^ 2 := le_of_mul_le_mul_left hf (by positivity)
    nlinarith [pow_le_one₀ (n := 2) hx0.le hx1.le, sq_nonneg x]
  have := chainGap_lt_greedyArea T X hDr hd
  simp only [incircle, cornerDisc_r]
  convert this using 2; ring

/-! ### The incircle, a gap disc and a corner disc elsewhere -/

/-- **Types 4.008, 4.010**: incircle, first chain disc `P` of `X`, the gap disc `Q` next to it on a side `k`
through `X`, and the first chain disc `C` of another corner `Y`. (4.008 when `k` is the side shared with `Y`,
4.010 otherwise.) -/
theorem config4008_lt (X : Fin 3) {k Y : Fin 3} (hk : k = X + 1 ∨ k = X + 2) (hXY : X ≠ Y)
    {I P Q C : Disc} (hI : ∀ k, TouchesSide T I k)
    (hP₁ : TouchesSide T P (X + 1)) (hP₂ : TouchesSide T P (X + 2)) (hPI : Touches P I)
    (hQ : TouchesSide T Q k) (hQI : Touches Q I) (hQP : Touches Q P)
    (hC₁ : TouchesSide T C (Y + 1)) (hC₂ : TouchesSide T C (Y + 2)) (hCI : Touches C I)
    (hPin : P.Inside T) (hPr : 0 ≤ P.r) (hQin : Q.Inside T) (hCin : C.Inside T) (hCr : 0 ≤ C.r) :
    I.r ^ 2 + P.r ^ 2 + Q.r ^ 2 + C.r ^ 2 < greedyArea T 4 := by
  obtain rfl := T.eq_incircle_of_touches_all hI
  obtain rfl := T.eq_chain_one X hP₁ hP₂ hPI hPin hPr
  obtain rfl := T.eq_chain_one Y hC₁ hC₂ hCI hCin hCr
  have hq := gap_radius X hk hQ hQI hQP hQin
  have := incircleGapCorner_lt_greedyArea T hXY
  unfold incircleGapCornerArea at this
  rw [hq]; simp only [incircle, cornerDisc_r]
  convert this using 2 <;> ring

end Config

end Malfatti
