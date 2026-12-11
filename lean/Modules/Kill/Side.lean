import Modules.Kill.Cell

/-!
# Discs standing on a side: frame, Ford relation, gap trapezoid, cell entry

Tools for the separation lemmas of the "K4 minus an edge" patterns (`Modules.Kill.Separation`).

* **Frame of side `k`** (`Kill.sx`, `Kill.sh`): position `x = u_k × p` along the side and height
  `h = 1 - ⟪u_k, p⟫` above it; `|p - q|² = Δx² + Δh²` (`Kill.frame_sq`), and for any other side `j`,
  `⟪u_j, p⟫ = α (1 - h) + β x` with `α = ⟪u_j, u_k⟫ < 1`, `β = u_k × u_j ≠ 0` (`Kill.dot_frame`).
* **Ford relation** (`Kill.ford_eq`, `Kill.ford_le`): two discs on side `k` that touch have
  `Δx² = 4 r r'`; two that do not overlap have `Δx² ≥ 4 r r'`.
* **Gap trapezoid** (`Kill.trapPoly`): for two touching discs `p`, `q` on side `k` with `x_p < x_q`, the
  quadrilateral with vertices `T_p, c_p, c_q, T_q` (touching points and centres). Its boundary is covered
  by `p`, `q` and side `k` (`Kill.trap_covered`; the segment `c_p c_q` lies in `p ∪ q`). A disc on side
  `k` strictly between `p` and `q` has its centre in it (`Kill.mem_trap_of_between`), and a disc with
  centre in it touches no side other than `k` (`Kill.not_touchesSide_of_mem_trap`), because every point
  of the trapezoid is strictly inside the other two sides (it is a convex combination of the four
  vertices, which are).
* **Cell entry** (`Kill.mem_cell_of_side`): a disc standing on a side `k` through corner `X`, nearer the
  vertex than the corner disc `o` (measured by `⟪u_j, T⟫` at the touching point `T` on `k`, `j` the other
  side through `X`), has its centre in the cell of `o`: otherwise the open disc would miss the cell, but
  it contains points of the cell just above its touching point.
-/

namespace Malfatti

namespace Kill

open Variational Triangle

variable {T : Triangle} {n : ℕ}

/-! ### The frame of a side -/

/-- Position along side `k`: `u_k × p`. -/
noncomputable def sx (T : Triangle) (k : Fin 3) (p : ℝ × ℝ) : ℝ := cross (T.normal k) p

/-- Height above side `k`: `1 - ⟪u_k, p⟫`. -/
noncomputable def sh (T : Triangle) (k : Fin 3) (p : ℝ × ℝ) : ℝ := 1 - dot (T.normal k) p

/-- The point at position `x` and height `h` over side `k`. -/
noncomputable def sp (T : Triangle) (k : Fin 3) (x h : ℝ) : ℝ × ℝ :=
  ((1 - h) * (T.normal k).1 - x * (T.normal k).2, (1 - h) * (T.normal k).2 + x * (T.normal k).1)

lemma sx_sp (k : Fin 3) (x h : ℝ) : sx T k (sp T k x h) = x := by
  have hu := normal_sq T k
  simp only [sx, sp, cross]
  linear_combination x * hu

lemma sh_sp (k : Fin 3) (x h : ℝ) : sh T k (sp T k x h) = h := by
  have hu := normal_sq T k
  simp only [sh, sp, dot]
  linear_combination (-(1 - h)) * hu

/-- `|p - q|² = (x_p - x_q)² + (h_p - h_q)²`. -/
lemma frame_sq (k : Fin 3) (p q : ℝ × ℝ) :
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (sx T k p - sx T k q) ^ 2 + (sh T k p - sh T k q) ^ 2 := by
  have hu := normal_sq T k
  simp only [sx, sh, cross, dot]
  linear_combination (-((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) * hu

/-- `⟪u_j, p⟫ = ⟪u_j, u_k⟫ (1 - h) + (u_k × u_j) x`. -/
lemma dot_frame (j k : Fin 3) (p : ℝ × ℝ) :
    dot (T.normal j) p = dot (T.normal j) (T.normal k) * (1 - sh T k p)
      + cross (T.normal k) (T.normal j) * sx T k p := by
  have hu := normal_sq T k
  simp only [sx, sh, cross, dot]
  linear_combination (-((T.normal j).1 * p.1 + (T.normal j).2 * p.2)) * hu

lemma sh_of_touchesSide {D : Disc} {k : Fin 3} (h : TouchesSide T D k) : sh T k D.centre = D.r := by
  unfold sh; unfold TouchesSide at h; linarith

lemma sqd_frame (k : Fin 3) (p : ℝ × ℝ) (D : Disc) :
    sqd p D = (sx T k p - sx T k D.centre) ^ 2 + (sh T k p - sh T k D.centre) ^ 2 := by
  rw [← frame_sq]; rfl

/-- **Ford relation** for two touching discs on side `k`. -/
lemma ford_eq {D E : Disc} {k : Fin 3} (hD : TouchesSide T D k) (hE : TouchesSide T E k)
    (h : Touches D E) : (sx T k D.centre - sx T k E.centre) ^ 2 = 4 * D.r * E.r := by
  have f := frame_sq (T := T) k D.centre E.centre
  rw [sh_of_touchesSide hD, sh_of_touchesSide hE] at f
  have h' : (D.r + E.r) ^ 2 = (D.centre.1 - E.centre.1) ^ 2 + (D.centre.2 - E.centre.2) ^ 2 := h
  linear_combination -h' - f

/-- **Ford inequality** for two non-overlapping discs on side `k`. -/
lemma ford_le {D E : Disc} {k : Fin 3} (hD : TouchesSide T D k) (hE : TouchesSide T E k)
    (h : D.NoOverlap E) : 4 * D.r * E.r ≤ (sx T k D.centre - sx T k E.centre) ^ 2 := by
  have f := frame_sq (T := T) k D.centre E.centre
  rw [sh_of_touchesSide hD, sh_of_touchesSide hE] at f
  have h' : (D.r + E.r) ^ 2 ≤ (D.centre.1 - E.centre.1) ^ 2 + (D.centre.2 - E.centre.2) ^ 2 := h
  nlinarith [f, h']

/-- Two non-overlapping discs of positive radius on side `k` have different positions. -/
lemma sx_ne {D E : Disc} {k : Fin 3} (hD : TouchesSide T D k) (hE : TouchesSide T E k)
    (h : D.NoOverlap E) (hrD : 0 < D.r) (hrE : 0 < E.r) : sx T k D.centre ≠ sx T k E.centre := by
  intro heq
  have := ford_le hD hE h
  rw [heq, sub_self] at this
  nlinarith [mul_pos hrD hrE]

/-! ### Two different normals -/

lemma dot_normal_lt_one {j k : Fin 3} (hjk : j ≠ k) : dot (T.normal j) (T.normal k) < 1 := by
  rcases fin3_ne_cases hjk with rfl | rfl
  · rw [T.dot_normal_succ]
    have := one_sub_cos4_pos T (j + 2); linarith
  · rw [dot_comm, T.dot_normal_succ]
    have := one_sub_cos4_pos T (k + 2); linarith

lemma cross_normal_ne_zero {j k : Fin 3} (hjk : j ≠ k) : cross (T.normal k) (T.normal j) ≠ 0 := by
  rcases fin3_ne_cases hjk with rfl | rfl
  · have h := T.cross_normal_succ j
    have hs := sin4_pos (T.pos (j + 2)) (T.lt_one (j + 2))
    have e : cross (T.normal (j + 1)) (T.normal j) = -cross (T.normal j) (T.normal (j + 1)) := by
      simp only [cross]; ring
    rw [e, h]; linarith
  · rw [T.cross_normal_succ]
    exact (sin4_pos (T.pos (k + 2)) (T.lt_one (k + 2))).ne'

/-! ### The gap trapezoid -/

/-- Normals of the four constraints of the trapezoid over side `k` between positions `xp < xq`, under
the segment from `(xp, rp)` to `(xq, rq)`. -/
noncomputable def trapN (T : Triangle) (k : Fin 3) (rp xp rq xq : ℝ) : Fin 4 → ℝ × ℝ
  | 0 => (-(T.normal k).2, (T.normal k).1)
  | 1 => ((T.normal k).2, -(T.normal k).1)
  | 2 => (-(T.normal k).1, -(T.normal k).2)
  | 3 => (-((rq - rp) * (T.normal k).2) + (xq - xp) * (T.normal k).1,
      (rq - rp) * (T.normal k).1 + (xq - xp) * (T.normal k).2)

/-- Offsets of the four constraints of the trapezoid. -/
noncomputable def trapO (rp xp rq xq : ℝ) : Fin 4 → ℝ
  | 0 => -xp
  | 1 => xq
  | 2 => 1
  | 3 => -((rq - rp) * xp) - (xq - xp) + (xq - xp) * rp

/-- The trapezoid `{xp ≤ x ≤ xq, 0 ≤ h, (xq - xp) (h - rp) ≤ (rq - rp) (x - xp)}` over side `k`. -/
noncomputable def trapPoly (T : Triangle) (k : Fin 3) (rp xp rq xq : ℝ) : Poly 4 :=
  ⟨trapN T k rp xp rq xq, trapO rp xp rq xq⟩

lemma trap_val {k : Fin 3} {rp xp rq xq : ℝ} {y : ℝ × ℝ} :
    (trapPoly T k rp xp rq xq).val 0 y = sx T k y - xp ∧
    (trapPoly T k rp xp rq xq).val 1 y = xq - sx T k y ∧
    (trapPoly T k rp xp rq xq).val 2 y = sh T k y ∧
    (trapPoly T k rp xp rq xq).val 3 y
      = (rq - rp) * (sx T k y - xp) - (xq - xp) * (sh T k y - rp) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Poly.val, trapPoly, trapN, trapO, sx, cross, dot]; ring
  · simp only [Poly.val, trapPoly, trapN, trapO, sx, cross, dot]; ring
  · simp only [Poly.val, trapPoly, trapN, trapO, sh, dot]; ring
  · simp only [Poly.val, trapPoly, trapN, trapO, sx, sh, cross, dot]; ring

lemma mem_trap_iff {k : Fin 3} {rp xp rq xq : ℝ} {y : ℝ × ℝ} :
    (trapPoly T k rp xp rq xq).Mem y ↔ xp ≤ sx T k y ∧ sx T k y ≤ xq ∧ 0 ≤ sh T k y ∧
      (xq - xp) * (sh T k y - rp) ≤ (rq - rp) * (sx T k y - xp) := by
  have v0 : (trapPoly T k rp xp rq xq).val 0 y = sx T k y - xp := by
    simp only [Poly.val, trapPoly, trapN, trapO, sx, cross, dot]; ring
  have v1 : (trapPoly T k rp xp rq xq).val 1 y = xq - sx T k y := by
    simp only [Poly.val, trapPoly, trapN, trapO, sx, cross, dot]; ring
  have v2 : (trapPoly T k rp xp rq xq).val 2 y = sh T k y := by
    simp only [Poly.val, trapPoly, trapN, trapO, sh, dot]; ring
  have v3 : (trapPoly T k rp xp rq xq).val 3 y
      = (rq - rp) * (sx T k y - xp) - (xq - xp) * (sh T k y - rp) := by
    simp only [Poly.val, trapPoly, trapN, trapO, sx, sh, cross, dot]; ring
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [v0] at h0
    rw [v1] at h1
    rw [v2] at h2
    rw [v3] at h3
    exact ⟨by linarith, by linarith, h2, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ j
    fin_cases j
    · show 0 ≤ (trapPoly T k rp xp rq xq).val 0 y
      rw [v0]; linarith
    · show 0 ≤ (trapPoly T k rp xp rq xq).val 1 y
      rw [v1]; linarith
    · show 0 ≤ (trapPoly T k rp xp rq xq).val 2 y
      rw [v2]; exact h2
    · show 0 ≤ (trapPoly T k rp xp rq xq).val 3 y
      rw [v3]; linarith

/-- **The segment between two touching centres is covered** (real algebra): with `d² = 4 rp rq`, a point
at offset `(X, H)` from `(xp, rp)` on the segment (`d H = (rq - rp) X`, `0 ≤ X ≤ d`) is within `rp` of
`(xp, rp)` or within `rq` of `(xq, rq)`. -/
lemma seg_cover_core {d X H rp rq : ℝ} (hd : 0 < d) (hX0 : 0 ≤ X) (hXd : X ≤ d)
    (hH : d * H = (rq - rp) * X) (ht : d ^ 2 = 4 * rp * rq) (hrp : 0 < rp) (hrq : 0 < rq) :
    X ^ 2 + H ^ 2 ≤ rp ^ 2 ∨ (X - d) ^ 2 + (H + rp - rq) ^ 2 ≤ rq ^ 2 := by
  have e1 : d ^ 2 * (X ^ 2 + H ^ 2) = (X * (rp + rq)) ^ 2 := by
    linear_combination X ^ 2 * ht + (d * H + (rq - rp) * X) * hH
  have e2 : d ^ 2 * ((X - d) ^ 2 + (H + rp - rq) ^ 2) = ((d - X) * (rp + rq)) ^ 2 := by
    linear_combination (X - d) ^ 2 * ht + (d * (H + rp - rq) + (rq - rp) * (X - d)) * hH
  have hd2 : 0 < d ^ 2 := by positivity
  rcases le_or_gt (X * (rp + rq)) (d * rp) with h | h
  · left
    have : (X * (rp + rq)) ^ 2 ≤ (d * rp) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have : d ^ 2 * (X ^ 2 + H ^ 2) ≤ d ^ 2 * rp ^ 2 := by rw [e1]; linarith [this]
    exact le_of_mul_le_mul_left this hd2
  · right
    have h' : (d - X) * (rp + rq) ≤ d * rq := by linarith
    have : ((d - X) * (rp + rq)) ^ 2 ≤ (d * rq) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h' 2
    have : d ^ 2 * ((X - d) ^ 2 + (H + rp - rq) ^ 2) ≤ d ^ 2 * rq ^ 2 := by rw [e2]; linarith [this]
    exact le_of_mul_le_mul_left this hd2

/-- The parameters of the trapezoid between discs `a` and `b` of a packing on side `k`. -/
noncomputable def trapOf (P : Packing T n) (k : Fin 3) (a b : Fin n) : Poly 4 :=
  trapPoly T k (P.disc a).r (sx T k (P.disc a).centre) (P.disc b).r (sx T k (P.disc b).centre)

/-- **The boundary of the gap trapezoid is covered** by the two discs and the side. -/
theorem trap_covered (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {k : Fin 3} {a b : Fin n}
    (ha : TouchesSide T (P.disc a) k) (hb : TouchesSide T (P.disc b) k)
    (hab : Touches (P.disc a) (P.disc b))
    (hlt : sx T k (P.disc a).centre < sx T k (P.disc b).centre) :
    (trapOf P k a b).Covered P (fun o => o = a ∨ o = b) := by
  intro y hy ⟨j, hj⟩
  obtain ⟨g0, g1, g2, g3⟩ := mem_trap_iff.1 hy
  obtain ⟨v0, v1, v2, v3⟩ := trap_val (T := T) (k := k) (rp := (P.disc a).r)
    (xp := sx T k (P.disc a).centre) (rq := (P.disc b).r) (xq := sx T k (P.disc b).centre) (y := y)
  have hra := hr a
  have hrb := hr b
  have qa := sqd_frame (T := T) k y (P.disc a)
  have qb := sqd_frame (T := T) k y (P.disc b)
  rw [sh_of_touchesSide ha] at qa
  rw [sh_of_touchesSide hb] at qb
  have hd : 0 < sx T k (P.disc b).centre - sx T k (P.disc a).centre := by linarith
  fin_cases j
  · -- `x = xa`: the left edge, inside `a`
    have v : (trapOf P k a b).val 0 y = 0 := hj
    rw [trapOf, v0] at v
    have hx : sx T k y = sx T k (P.disc a).centre := by linarith
    rw [hx] at g3 qa
    have hh : sh T k y ≤ (P.disc a).r := by nlinarith
    left
    refine ⟨a, Or.inl rfl, ?_⟩
    rw [qa]; nlinarith
  · -- `x = xb`: the right edge, inside `b`
    have v : (trapOf P k a b).val 1 y = 0 := hj
    rw [trapOf, v1] at v
    have hx : sx T k y = sx T k (P.disc b).centre := by linarith
    rw [hx] at g3 qb
    have hh : sh T k y ≤ (P.disc b).r := by nlinarith
    left
    refine ⟨b, Or.inr rfl, ?_⟩
    rw [qb]; nlinarith
  · -- `h = 0`: on the side
    have v : (trapOf P k a b).val 2 y = 0 := hj
    rw [trapOf, v2] at v
    right
    refine ⟨k, ?_⟩
    unfold sh at v; linarith
  · -- the segment `c_a c_b`
    have v : (trapOf P k a b).val 3 y = 0 := hj
    rw [trapOf, v3] at v
    have v' : (sx T k (P.disc b).centre - sx T k (P.disc a).centre) * (sh T k y - (P.disc a).r)
        = ((P.disc b).r - (P.disc a).r) * (sx T k y - sx T k (P.disc a).centre) := by linarith
    have ht := ford_eq ha hb hab
    rcases seg_cover_core hd (by linarith) (by linarith) v' (by rw [← ht]; ring) hra hrb with h | h
    · left; exact ⟨a, Or.inl rfl, by rw [qa]; linarith⟩
    · left; refine ⟨b, Or.inr rfl, ?_⟩
      rw [qb]
      have e1 : sx T k y - sx T k (P.disc b).centre = sx T k y - sx T k (P.disc a).centre
          - (sx T k (P.disc b).centre - sx T k (P.disc a).centre) := by ring
      have e2 : sh T k y - (P.disc b).r = sh T k y - (P.disc a).r + (P.disc a).r - (P.disc b).r := by
        ring
      rw [e1, e2]; exact h

/-- **A disc between two touching discs on a side lies in their gap trapezoid.** -/
theorem mem_trap_of_between (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {k : Fin 3}
    {a b m : Fin n} (hma : m ≠ a) (hmb : m ≠ b) (ha : TouchesSide T (P.disc a) k)
    (hb : TouchesSide T (P.disc b) k) (hm : TouchesSide T (P.disc m) k)
    (hab : Touches (P.disc a) (P.disc b))
    (h1 : sx T k (P.disc a).centre < sx T k (P.disc m).centre)
    (h2 : sx T k (P.disc m).centre < sx T k (P.disc b).centre) :
    (trapOf P k a b).Mem (P.disc m).centre := by
  have hra := hr a
  have hrb := hr b
  have hrm := hr m
  have sm := sh_of_touchesSide hm
  rw [trapOf, mem_trap_iff, sm]
  refine ⟨h1.le, h2.le, hrm.le, ?_⟩
  set xa := sx T k (P.disc a).centre
  set xb := sx T k (P.disc b).centre
  set xm := sx T k (P.disc m).centre
  set d := xb - xa with hd_def
  have hd : 0 < d := by linarith
  by_contra hg
  push Not at hg
  -- the point of the segment `c_a c_b` above the touching point of `m`
  set ℓ := (P.disc a).r + ((P.disc b).r - (P.disc a).r) * (xm - xa) / d with hℓ
  have hdℓ : d * (ℓ - (P.disc a).r) = ((P.disc b).r - (P.disc a).r) * (xm - xa) := by
    rw [hℓ]; field_simp; ring
  have hℓ0 : 0 < ℓ := by
    have : d * ℓ = (xb - xm) * (P.disc a).r + (xm - xa) * (P.disc b).r := by
      rw [hd_def] at hdℓ ⊢; linear_combination hdℓ
    have : 0 < d * ℓ := by
      rw [this]
      have := mul_pos (sub_pos.2 h2) hra
      have := mul_pos (sub_pos.2 h1) hrb
      linarith
    exact pos_of_mul_pos_right this hd.le
  have hℓm : ℓ < (P.disc m).r := by
    have : d * ℓ < d * (P.disc m).r := by linarith
    exact lt_of_mul_lt_mul_left this hd.le
  set y := sp T k xm ℓ
  have yx : sx T k y = xm := sx_sp k xm ℓ
  have yh : sh T k y = ℓ := sh_sp k xm ℓ
  have qm := sqd_frame (T := T) k y (P.disc m)
  rw [yx, yh, sm, sub_self] at qm
  have hym : sqd y (P.disc m) < (P.disc m).r ^ 2 := by rw [qm]; nlinarith
  have qa := sqd_frame (T := T) k y (P.disc a)
  rw [yx, yh, sh_of_touchesSide ha] at qa
  have qb := sqd_frame (T := T) k y (P.disc b)
  rw [yx, yh, sh_of_touchesSide hb] at qb
  have ht := ford_eq ha hb hab
  rcases seg_cover_core hd (by linarith) (by linarith) hdℓ (by rw [hd_def, ← ht]; ring) hra hrb
    with h | h
  · exact overlap_of_mem hrm hra.le hym (by rw [qa]; linarith) (P.noOverlap hma)
  · refine overlap_of_mem hrm hrb.le hym ?_ (P.noOverlap hmb)
    rw [qb]
    have e1 : xm - xb = xm - xa - d := by rw [hd_def]; ring
    have e2 : ℓ - (P.disc b).r = ℓ - (P.disc a).r + (P.disc a).r - (P.disc b).r := by ring
    rw [e1, e2]; exact h

/-- **The trapezoid is strictly inside the other two sides.** -/
theorem dot_lt_one_of_mem_trap (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {k j : Fin 3}
    (hjk : j ≠ k) {a b : Fin n} (ha : TouchesSide T (P.disc a) k) (hb : TouchesSide T (P.disc b) k)
    (hlt : sx T k (P.disc a).centre < sx T k (P.disc b).centre) {y : ℝ × ℝ}
    (hy : (trapOf P k a b).Mem y) : dot (T.normal j) y < 1 := by
  rw [trapOf, mem_trap_iff] at hy
  obtain ⟨g0, g1, g2, g3⟩ := hy
  have hα := dot_normal_lt_one (T := T) hjk
  have fy := dot_frame (T := T) j k y
  have fa := dot_frame (T := T) j k (P.disc a).centre
  have fb := dot_frame (T := T) j k (P.disc b).centre
  rw [sh_of_touchesSide ha] at fa
  rw [sh_of_touchesSide hb] at fb
  have ia := P.inside a j
  have ib := P.inside b j
  have hra := hr a
  have hrb := hr b
  set α := dot (T.normal j) (T.normal k)
  set β := cross (T.normal k) (T.normal j)
  set xa := sx T k (P.disc a).centre
  set xb := sx T k (P.disc b).centre
  set x := sx T k y
  set h := sh T k y
  set ra := (P.disc a).r
  set rb := (P.disc b).r
  have hd : 0 < xb - xa := by linarith
  have pa : α * (1 - ra) + β * xa ≤ 1 - ra := by
    have : dot (T.normal j) (P.disc a).centre + ra ≤ 1 := ia
    linarith
  have pb : α * (1 - rb) + β * xb ≤ 1 - rb := by
    have : dot (T.normal j) (P.disc b).centre + rb ≤ 1 := ib
    linarith
  have hS : 0 < (xb - x) * ra + (x - xa) * rb := by
    rcases eq_or_lt_of_le g0 with e | e
    · rw [← e, sub_self, zero_mul, add_zero]; exact mul_pos hd hra
    · have := mul_pos (sub_pos.2 e) hrb
      have := mul_nonneg (sub_nonneg.2 g1) hra.le
      linarith
  have m1 := mul_le_mul_of_nonneg_left pa (sub_nonneg.2 g1)
  have m2 := mul_le_mul_of_nonneg_left pb (sub_nonneg.2 g0)
  suffices (xb - xa) * dot (T.normal j) y < (xb - xa) * 1 from lt_of_mul_lt_mul_left this hd.le
  rw [fy]
  rcases le_or_gt 0 α with hα0 | hα0
  · -- `α ≥ 0`: drop the height
    have m3 := mul_nonneg (mul_nonneg hd.le hα0) g2
    have m4 := mul_pos (sub_pos.2 hα) hS
    nlinarith
  · -- `α < 0`: the height is at most the segment
    have m3 := mul_le_mul_of_nonneg_left g3 (neg_nonneg.2 hα0.le)
    nlinarith

/-- **A disc with centre in the gap trapezoid touches no side other than `k`.** -/
theorem not_touchesSide_of_mem_trap (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {k j : Fin 3}
    (hjk : j ≠ k) {a b e : Fin n} (hea : e ≠ a) (heb : e ≠ b) (ha : TouchesSide T (P.disc a) k)
    (hb : TouchesSide T (P.disc b) k) (hab : Touches (P.disc a) (P.disc b))
    (hlt : sx T k (P.disc a).centre < sx T k (P.disc b).centre)
    (he : (trapOf P k a b).Mem (P.disc e).centre) : ¬ TouchesSide T (P.disc e) j := by
  intro hej
  have hK := trap_covered P hr ha hb hab hlt
  set y : ℝ × ℝ := ((P.disc e).x + (P.disc e).r * (T.normal j).1,
    (P.disc e).y + (P.disc e).r * (T.normal j).2)
  have hu := normal_sq T j
  have hy : sqd y (P.disc e) ≤ (P.disc e).r ^ 2 := by
    simp only [y, sqd]
    nlinarith [hu]
  have hyK := Poly.subset_of_mem hK hr (W := fun o => o = a ∨ o = b) (by rintro (h | h) <;> contradiction)
    he hy
  have := dot_lt_one_of_mem_trap P hr hjk ha hb hlt hyK
  unfold TouchesSide at hej
  simp only [y, dot, Disc.centre] at this hej
  have e : (T.normal j).1 * ((P.disc e).x + (P.disc e).r * (T.normal j).1) +
      (T.normal j).2 * ((P.disc e).y + (P.disc e).r * (T.normal j).2) = 1 := by
    linear_combination hej + (P.disc e).r * hu
  linarith

/-- **Middle disc.** If `m` stands on side `k` strictly between two touching discs `a`, `b` on side `k`,
then `m` touches no other side, and neither does any disc other than `a`, `b` that touches `m`. -/
theorem middle_kill (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {k : Fin 3} {a b m : Fin n}
    (hma : m ≠ a) (hmb : m ≠ b) (ha : TouchesSide T (P.disc a) k) (hb : TouchesSide T (P.disc b) k)
    (hm : TouchesSide T (P.disc m) k) (hab : Touches (P.disc a) (P.disc b))
    (h1 : sx T k (P.disc a).centre < sx T k (P.disc m).centre)
    (h2 : sx T k (P.disc m).centre < sx T k (P.disc b).centre) :
    (∀ j, j ≠ k → ¬ TouchesSide T (P.disc m) j) ∧
      ∀ v, v ≠ a → v ≠ b → Touches (P.disc m) (P.disc v) → ∀ j, j ≠ k → ¬ TouchesSide T (P.disc v) j := by
  have hlt : sx T k (P.disc a).centre < sx T k (P.disc b).centre := h1.trans h2
  have hK := trap_covered P hr ha hb hab hlt
  have hcm := mem_trap_of_between P hr hma hmb ha hb hm hab h1 h2
  refine ⟨fun j hj => not_touchesSide_of_mem_trap P hr hj hma hmb ha hb hab hlt hcm,
    fun v hva hvb ht j hj => ?_⟩
  have hcv := Poly.mem_of_touches hK hr (W := fun o => o = a ∨ o = b)
    (by rintro (h | h) <;> contradiction) (by rintro (h | h) <;> contradiction) hcm ht
  exact not_touchesSide_of_mem_trap P hr hj hva hvb ha hb hab hlt hcv

/-- `middle_kill` with the two outer discs in either order. -/
theorem middle_kill' (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {k : Fin 3} {a b m : Fin n}
    (hma : m ≠ a) (hmb : m ≠ b) (ha : TouchesSide T (P.disc a) k) (hb : TouchesSide T (P.disc b) k)
    (hm : TouchesSide T (P.disc m) k) (hab : Touches (P.disc a) (P.disc b))
    (h : (sx T k (P.disc a).centre < sx T k (P.disc m).centre ∧
        sx T k (P.disc m).centre < sx T k (P.disc b).centre) ∨
      (sx T k (P.disc b).centre < sx T k (P.disc m).centre ∧
        sx T k (P.disc m).centre < sx T k (P.disc a).centre)) :
    (∀ j, j ≠ k → ¬ TouchesSide T (P.disc m) j) ∧
      ∀ v, v ≠ a → v ≠ b → Touches (P.disc m) (P.disc v) → ∀ j, j ≠ k → ¬ TouchesSide T (P.disc v) j := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact middle_kill P hr hma hmb ha hb hm hab h1 h2
  · obtain ⟨A, B⟩ := middle_kill P hr hmb hma hb ha hm (Rigid.touches_symm hab) h1 h2
    exact ⟨A, fun v hva hvb => B v hvb hva⟩

/-! ### Entering the cell of a corner disc along a side -/

/-- **Cell entry.** Let `o` be a disc at corner `X` and `e ≠ o` a disc standing on a side `k` through
`X`; let `j` be the other side through `X` and `κ = cos 4φ_X = ⟪u_j, u_k⟫`. If the touching point of `e`
on `k` is nearer the vertex than that of `o` (`⟪u_j, c_o⟫ + r_o κ < ⟪u_j, c_e⟫ + r_e κ`), the centre of
`e` lies in the cell of `o`. -/
theorem mem_cell_of_side (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {X : Fin 3} {o e : Fin n}
    (heo : e ≠ o) (ho1 : TouchesSide T (P.disc o) (X + 1)) (ho2 : TouchesSide T (P.disc o) (X + 2))
    {k j : Fin 3} (hkj : (k = X + 1 ∧ j = X + 2) ∨ (k = X + 2 ∧ j = X + 1))
    (he : TouchesSide T (P.disc e) k)
    (hlt : dot (T.normal j) (P.disc o).centre + (P.disc o).r * cos4 (T.t X)
      < dot (T.normal j) (P.disc e).centre + (P.disc e).r * cos4 (T.t X)) :
    (cellPoly T X (P.disc o).r).Mem (P.disc e).centre := by
  have hK := cell_covered P ho1 ho2
  have hκ : dot (T.normal j) (T.normal k) = cos4 (T.t X) := by
    rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [dot_comm]; exact T.dot_normal_corner X
    · exact T.dot_normal_corner X
  have hoj : TouchesSide T (P.disc o) j := by
    rcases hkj with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ho2
    · exact ho1
  have hk1 := one_add_cos4_pos T X
  have hk2 := one_sub_cos4_pos T X
  have hre := hr e
  have huk := normal_sq T k
  have iej := P.inside e j
  unfold TouchesSide at hoj he
  by_contra hc
  set κ := cos4 (T.t X)
  set δ := dot (T.normal j) (P.disc e).centre + (P.disc e).r * κ
    - (dot (T.normal j) (P.disc o).centre + (P.disc o).r * κ) with hδ
  have hδ0 : 0 < δ := by linarith
  set ε := min (P.disc e).r (δ / (1 + κ)) with hε
  have hε0 : 0 < ε := lt_min hre (div_pos hδ0 hk1)
  have hε1 : ε ≤ (P.disc e).r := min_le_left _ _
  have hε2 : ε * (1 + κ) ≤ δ := by
    have := min_le_right (P.disc e).r (δ / (1 + κ))
    rw [← hε] at this
    calc ε * (1 + κ) ≤ δ / (1 + κ) * (1 + κ) := mul_le_mul_of_nonneg_right this hk1.le
      _ = δ := by field_simp
  -- the point `c_e + (r_e - ε) u_k` just above the touching point of `e`
  set y : ℝ × ℝ := ((P.disc e).x + ((P.disc e).r - ε) * (T.normal k).1,
    (P.disc e).y + ((P.disc e).r - ε) * (T.normal k).2) with hy
  have hyd : sqd y (P.disc e) < (P.disc e).r ^ 2 := by
    have : sqd y (P.disc e) = ((P.disc e).r - ε) ^ 2 := by
      simp only [hy, sqd]; linear_combination ((P.disc e).r - ε) ^ 2 * huk
    rw [this]; nlinarith
  apply Poly.not_mem_of_not_mem hK hr (W := (· = o)) heo hc hyd
  have yk : dot (T.normal k) y = 1 - ε := by
    simp only [hy, dot, Disc.centre] at he ⊢; linear_combination he + ((P.disc e).r - ε) * huk
  have yj : dot (T.normal j) y = dot (T.normal j) (P.disc e).centre + ((P.disc e).r - ε) * κ := by
    rw [← hκ]; simp only [hy, dot, Disc.centre]; ring
  have ej : dot (T.normal j) (P.disc e).centre + (P.disc e).r ≤ 1 := iej
  have hκ1 : ((P.disc e).r - ε) * κ ≤ (P.disc e).r - ε := by
    have := mul_le_mul_of_nonneg_left (by linarith : κ ≤ 1) (by linarith : 0 ≤ (P.disc e).r - ε)
    linarith
  have yj1 : dot (T.normal j) y ≤ 1 := by rw [yj]; linarith
  have hsum : cellH T X (P.disc o).r ≤ dot (T.normal k) y + dot (T.normal j) y := by
    rw [yk, yj]; unfold cellH; nlinarith
  rw [mem_cellPoly_iff]
  rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by rw [yk]; linarith, yj1, hsum⟩
  · exact ⟨yj1, by rw [yk]; linarith, by linarith⟩

end Kill

end Malfatti
