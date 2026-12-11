import Modules.Rigidity.CornerRegion
import Modules.Comparison.MalfattiUnique

/-!
# Side frames: discs touching a side of the triangle

The configuration theorems for the rigid four-disc types (`Modules.Comparison.Config.*`) take contact
hypotheses (`Variational.TouchesSide`, `Variational.Touches`) and containment, and must recover the radii.
Most of the discs involved touch a side of the triangle, and for those everything reduces to the
classical one-dimensional picture of circles standing on a line.

**The frame of side `k`.** Write `u = u_k` for the outward normal of side `k`. Every point `p` is
`⟪u, p⟫ u + (u × p) u^⊥`, so for two discs `D`, `E`

  `|c_D - c_E|² = (⟪u, c_D⟫ - ⟪u, c_E⟫)² + (u × c_D - u × c_E)²`     (`dist_sq_decomp`).

A disc touching side `k` has `⟪u, c⟫ = 1 - r`, so it is described by its radius `r` and its *position*
`s = u × c` along the side. We orient positions towards a chosen corner `X` on side `k` (`Triangle.sidePos`).
Then, for discs `D`, `E` both touching side `k`:

* `D` and `E` touch iff `(s_D - s_E)² = 4 r_D r_E`, and do not overlap iff `4 r_D r_E ≤ (s_D - s_E)²`
  (`touches_iff_side`, `noOverlap_iff_side`);
* the incircle stands at `s = 0` with `r = 1`;
* the corner disc of radius `ρ` at `X` stands at `s = (1 - ρ) · 2x/(1 - x²)` (`x = t_X`), the one at the
  other corner `Y` of side `k` at `s = -(1 - ρ) · 2y/(1 - y²)` (`sidePos_cornerDisc`, `sidePos_cornerDisc_other`);
* containment in the other side through `X` reads `s (1 - x²) ≤ 2x (1 - r)` (`sidePos_mul_le_of_inside`).

On top of this: the first and second chain discs and the gap disc are forced by their contacts
(`eq_chain_one`, `eq_chain_two`, `gap_disc`), and a disc standing on a side between two others that it
does not overlap is bounded by Ford's relation (`ford_between`).
-/

namespace Malfatti

open Variational

namespace Triangle

variable (T : Triangle)

/-! ### The frame of a unit vector -/

/-- `⟪w, p⟫ = ⟪u, w⟫⟪u, p⟫ + (u × w)(u × p)` for a unit vector `u`. -/
lemma dot_decomp {u : ℝ × ℝ} (hu : dot u u = 1) (w p : ℝ × ℝ) :
    dot w p = dot u w * dot u p + cross u w * cross u p := by
  simp only [dot, cross] at hu ⊢
  linear_combination (-(w.1 * p.1 + w.2 * p.2)) * hu

/-- Squared distance of two centres in the frame of a unit vector `u`. -/
lemma dist_sq_decomp {u : ℝ × ℝ} (hu : dot u u = 1) (D E : Disc) :
    (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2
      = (dot u D.centre - dot u E.centre) ^ 2 + (cross u D.centre - cross u E.centre) ^ 2 := by
  simp only [dot, cross, Disc.centre] at hu ⊢
  linear_combination (-((D.x - E.x) ^ 2 + (D.y - E.y) ^ 2)) * hu

/-! ### Positions along a side -/

/-- Signed position of a disc along side `k`, measured from the touching point of the incircle. It is
oriented so that corner `X` lies on the positive side when `k` is a side through `X`
(`k = X + 1` or `k = X + 2`). -/
noncomputable def sidePos (X k : Fin 3) (D : Disc) : ℝ :=
  if k = X + 1 then cross (T.normal k) D.centre else -cross (T.normal k) D.centre

lemma sidePos_sub_sq (X k : Fin 3) (D E : Disc) :
    (T.sidePos X k D - T.sidePos X k E) ^ 2
      = (cross (T.normal k) D.centre - cross (T.normal k) E.centre) ^ 2 := by
  unfold sidePos; split_ifs <;> ring

lemma dist_sq_side (X k : Fin 3) (D E : Disc) :
    (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2
      = (dot (T.normal k) D.centre - dot (T.normal k) E.centre) ^ 2 + (T.sidePos X k D - T.sidePos X k E) ^ 2 := by
  rw [sidePos_sub_sq, dist_sq_decomp (T.dot_normal_self k)]

/-- Two discs standing on side `k`: the squared centre distance is `(r - r')² + (s - s')²`. -/
lemma dist_sq_of_touchesSide (X : Fin 3) {k : Fin 3} {D E : Disc} (hD : TouchesSide T D k)
    (hE : TouchesSide T E k) :
    (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2 = (D.r - E.r) ^ 2 + (T.sidePos X k D - T.sidePos X k E) ^ 2 := by
  rw [T.dist_sq_side X k]
  unfold TouchesSide at hD hE
  have : dot (T.normal k) D.centre - dot (T.normal k) E.centre = E.r - D.r := by linarith
  rw [this]; ring

/-- Two discs standing on side `k` touch iff `(s - s')² = 4 r r'`. -/
lemma touches_iff_side (X : Fin 3) {k : Fin 3} {D E : Disc} (hD : TouchesSide T D k)
    (hE : TouchesSide T E k) :
    Touches D E ↔ (T.sidePos X k D - T.sidePos X k E) ^ 2 = 4 * D.r * E.r := by
  unfold Touches
  rw [T.dist_sq_of_touchesSide X hD hE]
  have e : (D.r + E.r) ^ 2 = (D.r - E.r) ^ 2 + 4 * D.r * E.r := by ring
  constructor <;> intro h <;> linarith

/-- Two discs standing on side `k` do not overlap iff `4 r r' ≤ (s - s')²`. -/
lemma noOverlap_iff_side (X : Fin 3) {k : Fin 3} {D E : Disc} (hD : TouchesSide T D k)
    (hE : TouchesSide T E k) :
    D.NoOverlap E ↔ 4 * D.r * E.r ≤ (T.sidePos X k D - T.sidePos X k E) ^ 2 := by
  unfold Disc.NoOverlap
  rw [T.dist_sq_of_touchesSide X hD hE]
  have e : (D.r + E.r) ^ 2 = (D.r - E.r) ^ 2 + 4 * D.r * E.r := by ring
  constructor <;> intro h <;> linarith

lemma touchesSide_incircle (k : Fin 3) : TouchesSide T incircle k := by
  unfold TouchesSide; simp [incircle, dot, Disc.centre]

@[simp] lemma sidePos_incircle (X k : Fin 3) : T.sidePos X k incircle = 0 := by
  unfold sidePos; simp [incircle, cross, Disc.centre]

lemma cross_self (u : ℝ × ℝ) : cross u u = 0 := by simp only [cross]; ring

lemma cross_anti (u v : ℝ × ℝ) : cross u v = -cross v u := by simp only [cross]; ring

lemma add_two_ne_add_one (X : Fin 3) : X + 2 ≠ X + 1 := by fin_cases X <;> decide

/-- The corner disc of radius `ρ` at `X` stands at `s = (1 - ρ) · 2x / (1 - x²)` on both sides through `X`. -/
lemma sidePos_cornerDisc (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) (ρ : ℝ) :
    T.sidePos X k (T.cornerDisc X ρ) = (1 - ρ) * (2 * T.t X) / (1 - T.t X ^ 2) := by
  rw [← T.cornerScale_mul_sin4]
  rcases hk with rfl | rfl
  · rw [sidePos, ite_eq_left rfl, T.cross_cornerDisc, cross_self, T.cross_normal_corner]; ring
  · rw [sidePos, ite_eq_right (add_two_ne_add_one X), T.cross_cornerDisc, cross_self,
      cross_anti (T.normal (X + 2)), T.cross_normal_corner]; ring

/-- Positions towards the two corners of side `k` are opposite. -/
lemma sidePos_swap {X Y k : Fin 3} (hk : (k = X + 1 ∧ Y = X + 2) ∨ (k = X + 2 ∧ Y = X + 1)) (D : Disc) :
    T.sidePos Y k D = -T.sidePos X k D := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : X + 1 ≠ X + 2 + 1 := by fin_cases X <;> decide
    rw [sidePos, sidePos, ite_eq_right h1, ite_eq_left rfl]
  · have h1 : X + 2 = X + 1 + 1 := by fin_cases X <;> decide
    rw [sidePos, sidePos, ite_eq_left h1, ite_eq_right (add_two_ne_add_one X)]; ring

lemma other_side {X Y k : Fin 3} (hk : (k = X + 1 ∧ Y = X + 2) ∨ (k = X + 2 ∧ Y = X + 1)) :
    k = Y + 1 ∨ k = Y + 2 := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; fin_cases X <;> decide
  · left; fin_cases X <;> decide

/-- The corner disc of radius `ρ` at the other corner `Y` of side `k` stands at
`s = -(1 - ρ) · 2y / (1 - y²)`. -/
lemma sidePos_cornerDisc_other {X Y k : Fin 3} (hk : (k = X + 1 ∧ Y = X + 2) ∨ (k = X + 2 ∧ Y = X + 1))
    (ρ : ℝ) : T.sidePos X k (T.cornerDisc Y ρ) = -((1 - ρ) * (2 * T.t Y) / (1 - T.t Y ^ 2)) := by
  have h := T.sidePos_swap hk (T.cornerDisc Y ρ)
  rw [T.sidePos_cornerDisc Y (other_side hk)] at h
  linarith

/-- `sin 4φ · s ≤ (1 - cos 4φ)(1 - r)` is `s (1 - x²) ≤ 2x (1 - r)`. -/
lemma sin4_mul_le_iff {x s r : ℝ} (hx0 : 0 < x) :
    sin4 x * s ≤ (1 - cos4 x) * (1 - r) ↔ s * (1 - x ^ 2) ≤ 2 * x * (1 - r) := by
  have e1 : sin4 x * s = 4 * x * (s * (1 - x ^ 2)) / (1 + x ^ 2) ^ 2 := by unfold sin4; ring
  have e2 : (1 - cos4 x) * (1 - r) = 4 * x * (2 * x * (1 - r)) / (1 + x ^ 2) ^ 2 := by
    unfold cos4; field_simp; ring
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)]
  constructor
  · intro h; exact le_of_mul_le_mul_left h (by positivity)
  · intro h; exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **Containment for a disc on a side.** A disc in the triangle standing on side `k` through `X`
satisfies `s (1 - x²) ≤ 2x (1 - r)`: it does not cross the other side through `X`. -/
lemma sidePos_mul_le_of_inside (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) {D : Disc}
    (hD : D.Inside T) (hs : TouchesSide T D k) :
    T.sidePos X k D * (1 - T.t X ^ 2) ≤ 2 * T.t X * (1 - D.r) := by
  rw [← sin4_mul_le_iff (T.pos X)]
  unfold TouchesSide at hs
  rcases hk with rfl | rfl
  · have hin := hD (X + 2)
    rw [dot_decomp (T.dot_normal_self (X + 1)), T.dot_normal_corner, T.cross_normal_corner] at hin
    rw [sidePos, ite_eq_left rfl]
    rw [show dot (T.normal (X + 1)) D.centre = 1 - D.r by linarith] at hin
    linarith
  · have hin := hD (X + 1)
    rw [dot_decomp (T.dot_normal_self (X + 2)), dot_comm, T.dot_normal_corner,
      cross_anti (T.normal (X + 2)), T.cross_normal_corner] at hin
    rw [sidePos, ite_eq_right (add_two_ne_add_one X)]
    rw [show dot (T.normal (X + 2)) D.centre = 1 - D.r by linarith] at hin
    linarith

/-! ### Discs in a corner -/

/-- `Touches` is symmetric. -/
lemma touches_comm {D E : Disc} : Touches D E ↔ Touches E D := by
  unfold Touches; constructor <;> intro h <;> linarith

/-- The squared centre distance between corner discs of the same corner, in the form used by
`eq_chain_of_touch_same`. -/
lemma touches_cornerDisc_iff (X : Fin 3) (ρ ρ' : ℝ) :
    Touches (T.cornerDisc X ρ) (T.cornerDisc X ρ') ↔
      ((T.cornerDisc X ρ).x - (T.cornerDisc X ρ').x) ^ 2
        + ((T.cornerDisc X ρ).y - (T.cornerDisc X ρ').y) ^ 2 = (ρ + ρ') ^ 2 := by
  unfold Touches; simp only [cornerDisc_r]; constructor <;> intro h <;> linarith

/-- **The first chain disc.** A disc in the triangle touching both sides at corner `X` and the incircle is
the corner disc of radius `x²`. -/
lemma eq_chain_one (X : Fin 3) {P : Disc} (h1 : TouchesSide T P (X + 1)) (h2 : TouchesSide T P (X + 2))
    (hPI : Touches P incircle) (hP : P.Inside T) (hr : 0 ≤ P.r) :
    P = T.cornerDisc X (T.t X ^ 2) := by
  have hc := T.eq_cornerDisc_of_touches X h1 h2
  have h := eq_chain_of_touch_same T X (ρ := 1) (ρ' := P.r) hr (Disc.radius_le_one hP)
  rw [hc, ← T.cornerDisc_one X, touches_comm, touches_cornerDisc_iff] at hPI
  rw [hc, h hPI, mul_one]

/-- **The second chain disc.** A disc in the triangle touching both sides at corner `X` and the first chain
disc there, and not overlapping the incircle, is the corner disc of radius `x⁴`. -/
lemma eq_chain_two (X : Fin 3) {P : Disc} (h1 : TouchesSide T P (X + 1)) (h2 : TouchesSide T P (X + 2))
    (hPP : Touches P (T.cornerDisc X (T.t X ^ 2))) (hPI : P.NoOverlap incircle) (hr : 0 ≤ P.r) :
    P = T.cornerDisc X (T.t X ^ 4) := by
  have hc := T.eq_cornerDisc_of_touches X h1 h2
  have ht0 := T.pos X
  have ht1 := T.lt_one X
  rw [hc] at hPP hPI
  rw [touches_comm, touches_cornerDisc_iff] at hPP
  rcases le_total P.r (T.t X ^ 2) with hle | hle
  · have := eq_chain_of_touch_same T X hr hle hPP
    rw [hc, this]; ring_nf
  · -- otherwise the first chain disc is the next disc after `P`, so `P` is the incircle
    have hPP' : ((T.cornerDisc X P.r).x - (T.cornerDisc X (T.t X ^ 2)).x) ^ 2
        + ((T.cornerDisc X P.r).y - (T.cornerDisc X (T.t X ^ 2)).y) ^ 2 = (P.r + T.t X ^ 2) ^ 2 := by
      linarith
    have := eq_chain_of_touch_same T X (by positivity) hle hPP'
    have hr1 : P.r = 1 := by
      have : T.t X ^ 2 * (P.r - 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    rw [hr1, T.cornerDisc_one] at hPI
    unfold Disc.NoOverlap at hPI
    simp [incircle] at hPI

end Triangle

/-! ### One-dimensional algebra on a side -/

namespace SideAlg

/-- **Ford between two discs.** A disc standing on a line between two others that it does not overlap
(positions `σ ≤ s ≤ τ`, radii `a²`, `b²`) has `4 r (a + b)² ≤ (τ - σ)²`. -/
lemma ford_between {a b σ τ s r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hσ : σ ≤ s) (hτ : s ≤ τ)
    (h1 : 4 * r * a ^ 2 ≤ (s - σ) ^ 2) (h2 : 4 * r * b ^ 2 ≤ (τ - s) ^ 2) :
    4 * r * (a + b) ^ 2 ≤ (τ - σ) ^ 2 := by
  -- the cross term: `(4 r a b)² ≤ ((s - σ)(τ - s))²`, both sides of the square non-negative
  have hA : 0 ≤ s - σ := by linarith
  have hB : 0 ≤ τ - s := by linarith
  have h3 : (4 * r * a * b) ^ 2 ≤ ((s - σ) * (τ - s)) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
    nlinarith
  have h4 : 4 * r * a * b ≤ (s - σ) * (τ - s) :=
    (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg hA hB) (by norm_num : (2 : ℕ) ≠ 0)).1 h3
  nlinarith

/-- A disc standing on a side between the touching points of the incircle (`s = 0`) and of the first
chain disc (`s = 2x`, radius `x²`), overlapping neither, has radius at most the gap radius `x²/(1+x)²`. -/
lemma le_gap_of_between {x s r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (h0 : 0 ≤ s) (h1 : s ≤ 2 * x)
    (hI : 4 * r * 1 ≤ (s - 0) ^ 2) (hP : 4 * r * x ^ 2 ≤ (2 * x - s) ^ 2) :
    r ≤ x ^ 2 / (1 + x) ^ 2 := by
  have := ford_between (a := 1) (b := x) zero_le_one hx.le hr h0 h1 (by simpa using hI) hP
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **The gap disc, algebraically.** A disc on a side touching the incircle (`s² = 4r`), touching the first
chain disc at `s = 2x` (`(s - 2x)² = 4 r x²`) and not crossing the other side (`s (1 - x²) ≤ 2x (1 - r)`) has
`s = 2x/(1 + x)` and `r = x²/(1 + x)²`. -/
lemma gap_core {x s r : ℝ} (hx0 : 0 < x) (hI : s ^ 2 = 4 * r)
    (hP : (s - 2 * x) ^ 2 = 4 * r * x ^ 2) (hin : s * (1 - x ^ 2) ≤ 2 * x * (1 - r)) :
    s * (1 + x) = 2 * x ∧ r * (1 + x) ^ 2 = x ^ 2 := by
  -- `q = s/2`: `q² = r`, `(q - x)² = q² x²`, `(q - x)(1 + q x) ≤ 0`
  set q := s / 2 with hq
  have hs : s = 2 * q := by rw [hq]; ring
  rw [hs] at hI hP hin
  have hr : r = q ^ 2 := by linarith
  rw [hr] at hP hin
  have hP' : (x - q) ^ 2 = (q * x) ^ 2 := by nlinarith
  have hin' : (q - x) * (1 + q * x) ≤ 0 := by nlinarith
  rcases le_or_gt 0 q with hq0 | hq0
  · have hqx : q ≤ x := by
      by_contra h; rw [not_le] at h
      have : 0 < (q - x) * (1 + q * x) := mul_pos (by linarith) (by positivity)
      linarith
    have e : x - q = q * x := by
      have := (pow_left_inj₀ (by linarith) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hP'
      exact this
    constructor
    · rw [hs]; linarith
    · have h' : q * (1 + x) = x := by linarith
      rw [hr]
      calc q ^ 2 * (1 + x) ^ 2 = (q * (1 + x)) ^ 2 := by ring
        _ = x ^ 2 := by rw [h']
  · -- `q < 0`: `x - q = -q x`, impossible
    have e : x - q = -(q * x) := by
      have h2 : (x - q) ^ 2 = (-(q * x)) ^ 2 := by rw [hP']; ring
      exact (pow_left_inj₀ (by linarith) (by nlinarith) (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    nlinarith

/-- Beyond a corner disc (towards its corner) a disc on the side is smaller: containment
`s (1 - x²) ≤ 2x (1 - r)` against the corner disc's equality `σ (1 - x²) = 2x (1 - ρ)`. -/
lemma lt_of_beyond {x s σ r ρ : ℝ} (hx : 0 < x) (h1x : 0 < 1 - x ^ 2)
    (hin : s * (1 - x ^ 2) ≤ 2 * x * (1 - r)) (hσ : σ * (1 - x ^ 2) = 2 * x * (1 - ρ)) (h : σ < s) :
    r < ρ := by
  have : σ * (1 - x ^ 2) < s * (1 - x ^ 2) := mul_lt_mul_of_pos_right h h1x
  have : 2 * x * (1 - ρ) < 2 * x * (1 - r) := by linarith
  have := lt_of_mul_lt_mul_left this (by linarith : (0 : ℝ) ≤ 2 * x)
  linarith

/-- **Between two touching discs.** Discs at `σ_b ≤ σ_a` with radii `ρ_b, ρ_a > 0` touch each other; a disc
touching both is between them, provided it would be smaller than the nearer one outside (`hA`, `hB`). -/
lemma between_of_touch {σa σb s r ρa ρb : ℝ} (hab : σb ≤ σa) (ha : 0 < ρa) (hb : 0 < ρb)
    (e1 : (s - σa) ^ 2 = 4 * r * ρa) (e2 : (s - σb) ^ 2 = 4 * r * ρb) (e3 : (σa - σb) ^ 2 = 4 * ρa * ρb)
    (hA : σa < s → r < ρa) (hB : s < σb → r < ρb) : σb ≤ s ∧ s ≤ σa := by
  constructor
  · by_contra h; rw [not_le] at h
    have hr := hB h
    have h1 : σa - σb < σa - s := by linarith
    have h2 : (σa - σb) ^ 2 < (σa - s) ^ 2 := pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
    have h3 : r * ρa < ρb * ρa := mul_lt_mul_of_pos_right hr ha
    nlinarith
  · by_contra h; rw [not_le] at h
    have hr := hA h
    have h1 : σa - σb < s - σb := by linarith
    have h2 : (σa - σb) ^ 2 < (s - σb) ^ 2 := pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
    have h3 : r * ρb < ρa * ρb := mul_lt_mul_of_pos_right hr hb
    nlinarith

end SideAlg

namespace Triangle

variable (T : Triangle)

open SideAlg

lemma sidePos_chain_one (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) :
    T.sidePos X k (T.cornerDisc X (T.t X ^ 2)) = 2 * T.t X := by
  rw [T.sidePos_cornerDisc X hk]
  have : 1 - T.t X ^ 2 ≠ 0 := by have := T.pos X; have := T.lt_one X; nlinarith
  field_simp

lemma touchesSide_cornerDisc (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) (ρ : ℝ) :
    TouchesSide T (T.cornerDisc X ρ) k := by
  unfold TouchesSide
  rcases hk with rfl | rfl
  · rw [T.dot_cornerDisc_next]; simp
  · rw [T.dot_cornerDisc_prev]; simp

/-- **The gap disc.** A disc in the triangle standing on side `k` through corner `X`, touching the incircle
and the first chain disc of `X`, stands at `s = 2x/(1+x)` and has radius `x²/(1+x)²`. -/
lemma gap_disc (X : Fin 3) {k : Fin 3} (hk : k = X + 1 ∨ k = X + 2) {Q : Disc}
    (hQ : TouchesSide T Q k) (hQI : Touches Q incircle) (hQP : Touches Q (T.cornerDisc X (T.t X ^ 2)))
    (hin : Q.Inside T) :
    T.sidePos X k Q * (1 + T.t X) = 2 * T.t X ∧ Q.r * (1 + T.t X) ^ 2 = T.t X ^ 2 := by
  have h1 := (T.touches_iff_side X hQ (T.touchesSide_incircle k)).1 hQI
  have h2 := (T.touches_iff_side X hQ (T.touchesSide_cornerDisc X hk _)).1 hQP
  rw [sidePos_incircle] at h1
  rw [sidePos_chain_one T X hk, cornerDisc_r] at h2
  simp only [incircle, sub_zero, mul_one] at h1
  exact gap_core (T.pos X) h1 (by linarith) (T.sidePos_mul_le_of_inside X hk hin hQ)

end Triangle

end Malfatti
