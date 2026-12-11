import Modules.Kill.Basic

/-!
# Kill lemma INTERSTICE: four mutually tangent discs

**Of four mutually tangent discs in `T`, one touches no
side** (it lies in the interstice of the other three).

*Proof.* Let `c_a, …, c_d` be the centres. Signed double areas give an affine dependence
`∑ μ_i c_i = 0`, `∑ μ_i = 0` with `μ_a = [c_b c_c c_d]`, `μ_b = -[c_a c_c c_d]`, `μ_c = [c_a c_b c_d]`,
`μ_d = -[c_a c_b c_c]`; by Heron every `μ_i ≠ 0` (`Kill.cross_ne_zero_of_touches`). Then
`∑_{i<j} μ_i μ_j |c_i - c_j|² = (∑ μ_i)(∑ μ_i |c_i|²) - |∑ μ_i c_i|² = 0`, and inserting
`|c_i - c_j| = r_i + r_j` gives, with `w_i = μ_i r_i`, the Descartes-type relation
`(∑ w_i)² = 2 ∑ w_i²` (`Kill.descartes_core`). Consequences:
* the signs of the `μ_i` cannot split two against two: with `P` the sum of the positive `w`'s and `N`
  the sum of the absolute values of the negative ones, `(P - N)² = 2 ∑ w² ≥ P² + N²` forces
  `P N ≤ 0` (`Kill.two_two_core`);
* so (as `∑ μ = 0`) one index `m` has the opposite sign to the other three: `c_m` is a convex
  combination of the other centres. If disc `m` touched side `k`, then taking `⟪u_k, ·⟫` of
  `μ_m c_m = -∑_{j ≠ m} μ_j c_j` and using `⟪u_k, c_j⟫ ≤ 1 - r_j` gives `N ≤ w_m`, while the
  relation gives `N² - 2 w_m N - w_m² = 2 ∑_{j ≠ m} w_j² ≥ 0`, impossible for `0 ≤ N ≤ w_m`,
  `w_m > 0` (`Kill.isolated_no_side`).
-/

namespace Malfatti

namespace Kill

open Variational Triangle

/-- Signed double area of the triangle of centres `p q r`. -/
def area2 (p q r : Disc) : ℝ := (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)

/-- **The Descartes-type relation.** If `∑ μ_i = 0` and `∑ μ_i c_i = 0` for four mutually tangent
discs, then `(∑ μ_i r_i)² = 2 ∑ (μ_i r_i)²`. -/
lemma descartes_core {μa μb μc μd : ℝ} {Da Db Dc Dd : Disc} (h0 : μa + μb + μc + μd = 0)
    (hx : μa * Da.x + μb * Db.x + μc * Dc.x + μd * Dd.x = 0)
    (hy : μa * Da.y + μb * Db.y + μc * Dc.y + μd * Dd.y = 0)
    (hab : Touches Da Db) (hac : Touches Da Dc) (had : Touches Da Dd) (hbc : Touches Db Dc)
    (hbd : Touches Db Dd) (hcd : Touches Dc Dd) :
    (μa * Da.r + μb * Db.r + μc * Dc.r + μd * Dd.r) ^ 2
      = 2 * ((μa * Da.r) ^ 2 + (μb * Db.r) ^ 2 + (μc * Dc.r) ^ 2 + (μd * Dd.r) ^ 2) := by
  unfold Touches at hab hac had hbc hbd hcd
  linear_combination μa * μb * hab + μa * μc * hac + μa * μd * had + μb * μc * hbc + μb * μd * hbd
    + μc * μd * hcd
    + (μa * (Da.x ^ 2 + Da.y ^ 2) + μb * (Db.x ^ 2 + Db.y ^ 2) + μc * (Dc.x ^ 2 + Dc.y ^ 2)
      + μd * (Dd.x ^ 2 + Dd.y ^ 2) - (μa * Da.r ^ 2 + μb * Db.r ^ 2 + μc * Dc.r ^ 2 + μd * Dd.r ^ 2))
      * h0
    - (μa * Da.x + μb * Db.x + μc * Dc.x + μd * Dd.x) * hx
    - (μa * Da.y + μb * Db.y + μc * Dc.y + μd * Dd.y) * hy

/-- **No two-against-two sign split.** If `a, b > 0 > c, d` and the radii are positive, the relation
`(∑ w)² = 2 ∑ w²` fails. -/
lemma two_two_core {a b c d ra rb rc rd : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c < 0) (hd : d < 0)
    (hra : 0 < ra) (hrb : 0 < rb) (hrc : 0 < rc) (hrd : 0 < rd)
    (hid : (a * ra + b * rb + c * rc + d * rd) ^ 2
      = 2 * ((a * ra) ^ 2 + (b * rb) ^ 2 + (c * rc) ^ 2 + (d * rd) ^ 2)) : False := by
  have hP : 0 < a * ra + b * rb := by positivity
  have hN : 0 < -(c * rc + d * rd) := by nlinarith [mul_pos_of_neg_of_neg hc (neg_neg_of_pos hrc)]
  nlinarith [sq_nonneg (a * ra - b * rb), sq_nonneg (c * rc - d * rd), mul_pos hP hN]

/-- **The isolated disc touches no side.** If `μ_m > 0 ≥ μ_j, μ_k, μ_l`, `∑ μ = 0`, `∑ μ c = 0` and
the Descartes-type relation holds, then disc `m` touches no side (the other three lying in `T`). -/
lemma isolated_no_side {T : Triangle} {Dm Dj Dk Dl : Disc} {m j k l : ℝ} (hm : 0 < m) (hj : j ≤ 0)
    (hk : k ≤ 0) (hl : l ≤ 0) (h0 : m + j + k + l = 0)
    (hx : m * Dm.x + j * Dj.x + k * Dk.x + l * Dl.x = 0)
    (hy : m * Dm.y + j * Dj.y + k * Dk.y + l * Dl.y = 0)
    (hid : (m * Dm.r + j * Dj.r + k * Dk.r + l * Dl.r) ^ 2
      = 2 * ((m * Dm.r) ^ 2 + (j * Dj.r) ^ 2 + (k * Dk.r) ^ 2 + (l * Dl.r) ^ 2))
    (hrm : 0 < Dm.r) (hrj : 0 ≤ Dj.r) (hrk : 0 ≤ Dk.r) (hrl : 0 ≤ Dl.r) (hDj : Dj.Inside T)
    (hDk : Dk.Inside T) (hDl : Dl.Inside T) (s : Fin 3) : ¬ TouchesSide T Dm s := by
  intro hs
  unfold TouchesSide at hs
  have ij := hDj s
  have ik := hDk s
  have il := hDl s
  simp only [dot, Disc.centre] at hs ij ik il
  set u1 := (T.normal s).1
  set u2 := (T.normal s).2
  -- `m ⟪u, c_m⟫ = -(j ⟪u, c_j⟫ + k ⟪u, c_k⟫ + l ⟪u, c_l⟫)`
  have hc : m * (u1 * Dm.x + u2 * Dm.y) = -(j * (u1 * Dj.x + u2 * Dj.y) + k * (u1 * Dk.x + u2 * Dk.y)
      + l * (u1 * Dl.x + u2 * Dl.y)) := by linear_combination u1 * hx + u2 * hy
  have mj := mul_le_mul_of_nonneg_left ij (neg_nonneg.2 hj)
  have mk := mul_le_mul_of_nonneg_left ik (neg_nonneg.2 hk)
  have ml := mul_le_mul_of_nonneg_left il (neg_nonneg.2 hl)
  -- hence `N ≤ w_m`, with `N = -(j r_j + k r_k + l r_l) ≥ 0`
  have hNw : -(j * Dj.r + k * Dk.r + l * Dl.r) ≤ m * Dm.r := by nlinarith
  have hN0 : 0 ≤ -(j * Dj.r + k * Dk.r + l * Dl.r) := by
    have := mul_nonpos_of_nonpos_of_nonneg hj hrj
    have := mul_nonpos_of_nonpos_of_nonneg hk hrk
    have := mul_nonpos_of_nonpos_of_nonneg hl hrl
    linarith
  have hw : 0 < m * Dm.r := mul_pos hm hrm
  set N := -(j * Dj.r + k * Dk.r + l * Dl.r) with hN_def
  set w := m * Dm.r
  have h1 : (w - N) ^ 2 ≤ w ^ 2 := by nlinarith
  have h2 : 2 * w ^ 2 ≤ (w - N) ^ 2 := by
    have e : m * Dm.r + j * Dj.r + k * Dk.r + l * Dl.r = w - N := by rw [hN_def]; ring
    rw [e] at hid
    nlinarith [sq_nonneg (j * Dj.r), sq_nonneg (k * Dk.r), sq_nonneg (l * Dl.r)]
  nlinarith

/-- **INTERSTICE.** Of four mutually tangent discs of positive radius in `T`, one touches no side. -/
theorem interstice {T : Triangle} {Da Db Dc Dd : Disc} (hra : 0 < Da.r) (hrb : 0 < Db.r)
    (hrc : 0 < Dc.r) (hrd : 0 < Dd.r) (hab : Touches Da Db) (hac : Touches Da Dc)
    (had : Touches Da Dd) (hbc : Touches Db Dc) (hbd : Touches Db Dd) (hcd : Touches Dc Dd)
    (hia : Da.Inside T) (hib : Db.Inside T) (hic : Dc.Inside T) (hid : Dd.Inside T) :
    (∀ k, ¬ TouchesSide T Da k) ∨ (∀ k, ¬ TouchesSide T Db k) ∨ (∀ k, ¬ TouchesSide T Dc k) ∨
      (∀ k, ¬ TouchesSide T Dd k) := by
  -- the affine dependence of the centres
  set a := area2 Db Dc Dd with ha_def
  set b := -area2 Da Dc Dd with hb_def
  set c := area2 Da Db Dd with hc_def
  set d := -area2 Da Db Dc with hd_def
  have h0 : a + b + c + d = 0 := by simp only [ha_def, hb_def, hc_def, hd_def, area2]; ring
  have hx : a * Da.x + b * Db.x + c * Dc.x + d * Dd.x = 0 := by
    simp only [ha_def, hb_def, hc_def, hd_def, area2]; ring
  have hy : a * Da.y + b * Db.y + c * Dc.y + d * Dd.y = 0 := by
    simp only [ha_def, hb_def, hc_def, hd_def, area2]; ring
  have hD := descartes_core h0 hx hy hab hac had hbc hbd hcd
  -- every coefficient is nonzero (Heron)
  have na : a ≠ 0 := cross_ne_zero_of_touches hrb hrc hrd hbc hbd hcd
  have nb : b ≠ 0 := neg_ne_zero.2 (cross_ne_zero_of_touches hra hrc hrd hac had hcd)
  have nc : c ≠ 0 := cross_ne_zero_of_touches hra hrb hrd hab had hbd
  have nd : d ≠ 0 := neg_ne_zero.2 (cross_ne_zero_of_touches hra hrb hrc hab hac hbc)
  -- the negated dependence, for an isolated negative coefficient
  have h0' : -a + -b + -c + -d = 0 := by linarith
  have hx' : -a * Da.x + -b * Db.x + -c * Dc.x + -d * Dd.x = 0 := by linear_combination -hx
  have hy' : -a * Da.y + -b * Db.y + -c * Dc.y + -d * Dd.y = 0 := by linear_combination -hy
  have hD' : (-a * Da.r + -b * Db.r + -c * Dc.r + -d * Dd.r) ^ 2
      = 2 * ((-a * Da.r) ^ 2 + (-b * Db.r) ^ 2 + (-c * Dc.r) ^ 2 + (-d * Dd.r) ^ 2) := by
    linear_combination hD
  rcases lt_or_gt_of_ne na with sa | sa <;> rcases lt_or_gt_of_ne nb with sb | sb <;>
    rcases lt_or_gt_of_ne nc with sc | sc <;> rcases lt_or_gt_of_ne nd with sd | sd
  -- (a, b, c, d) signs, `-` before `+`
  · exfalso; linarith
  · -- `- - - +`: `d` isolated
    exact Or.inr (Or.inr (Or.inr (isolated_no_side sd sa.le sb.le sc.le (by linarith)
      (by linear_combination hx) (by linear_combination hy) (by linear_combination hD) hrd hra.le
      hrb.le hrc.le hia hib hic)))
  · -- `- - + -`: `c` isolated
    exact Or.inr (Or.inr (Or.inl (isolated_no_side sc sa.le sb.le sd.le (by linarith)
      (by linear_combination hx) (by linear_combination hy) (by linear_combination hD) hrc hra.le
      hrb.le hrd.le hia hib hid)))
  · exfalso; exact two_two_core sc sd sa sb hrc hrd hra hrb (by linear_combination hD)
  · -- `- + - -`: `b` isolated
    exact Or.inr (Or.inl (isolated_no_side sb sa.le sc.le sd.le (by linarith)
      (by linear_combination hx) (by linear_combination hy) (by linear_combination hD) hrb hra.le
      hrc.le hrd.le hia hic hid))
  · exfalso; exact two_two_core sb sd sa sc hrb hrd hra hrc (by linear_combination hD)
  · exfalso; exact two_two_core sb sc sa sd hrb hrc hra hrd (by linear_combination hD)
  · -- `- + + +`: `a` isolated (negative)
    exact Or.inl (isolated_no_side (neg_pos.2 sa) (neg_nonpos.2 sb.le) (neg_nonpos.2 sc.le)
      (neg_nonpos.2 sd.le) h0' hx' hy' hD' hra hrb.le hrc.le hrd.le hib hic hid)
  · -- `+ - - -`: `a` isolated
    exact Or.inl (isolated_no_side sa sb.le sc.le sd.le h0 hx hy hD hra hrb.le hrc.le hrd.le hib hic
      hid)
  · exfalso; exact two_two_core sa sd sb sc hra hrd hrb hrc (by linear_combination hD)
  · exfalso; exact two_two_core sa sc sb sd hra hrc hrb hrd (by linear_combination hD)
  · -- `+ - + +`: `b` isolated (negative)
    exact Or.inr (Or.inl (isolated_no_side (neg_pos.2 sb) (neg_nonpos.2 sa.le) (neg_nonpos.2 sc.le)
      (neg_nonpos.2 sd.le) (by linarith) (by linear_combination hx') (by linear_combination hy')
      (by linear_combination hD') hrb hra.le hrc.le hrd.le hia hic hid))
  · exfalso; exact two_two_core sa sb sc sd hra hrb hrc hrd hD
  · -- `+ + - +`: `c` isolated (negative)
    exact Or.inr (Or.inr (Or.inl (isolated_no_side (neg_pos.2 sc) (neg_nonpos.2 sa.le)
      (neg_nonpos.2 sb.le) (neg_nonpos.2 sd.le) (by linarith) (by linear_combination hx')
      (by linear_combination hy') (by linear_combination hD') hrc hra.le hrb.le hrd.le hia hib hid)))
  · -- `+ + + -`: `d` isolated (negative)
    exact Or.inr (Or.inr (Or.inr (isolated_no_side (neg_pos.2 sd) (neg_nonpos.2 sa.le)
      (neg_nonpos.2 sb.le) (neg_nonpos.2 sc.le) (by linarith) (by linear_combination hx')
      (by linear_combination hy') (by linear_combination hD') hrd hra.le hrb.le hrc.le hia hib hic)))
  · exfalso; linarith

/-- **INTERSTICE, kill form for packings.** In a packing with positive radii, four pairwise touching
discs `a, b, c, d` cannot all touch sides. -/
theorem interstice_kill {T : Triangle} {n : ℕ} (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r)
    {a b c d : Fin n} (hab : Touches (P.disc a) (P.disc b)) (hac : Touches (P.disc a) (P.disc c))
    (had : Touches (P.disc a) (P.disc d)) (hbc : Touches (P.disc b) (P.disc c))
    (hbd : Touches (P.disc b) (P.disc d)) (hcd : Touches (P.disc c) (P.disc d))
    {ka kb kc kd : Fin 3} (hka : TouchesSide T (P.disc a) ka) (hkb : TouchesSide T (P.disc b) kb)
    (hkc : TouchesSide T (P.disc c) kc) (hkd : TouchesSide T (P.disc d) kd) : False := by
  rcases interstice (hr a) (hr b) (hr c) (hr d) hab hac had hbc hbd hcd (P.inside a) (P.inside b)
    (P.inside c) (P.inside d) with h | h | h | h
  · exact h ka hka
  · exact h kb hkb
  · exact h kc hkc
  · exact h kd hkd

end Kill

end Malfatti
