import Modules.Rigidity.Locked

/-!
# Optimal packings are infinitesimally rigid

Let `P` be an optimal packing (`Packing.Optimal`) whose discs all have positive radius. A
*first-order flex* of `P` (`Packing.IsFlex`) is a velocity `(dc i, dr i)` for every centre and radius
that keeps every contact to first order:

* for each side `k` touched by disc `i`: `⟪u_k, dc i⟫ + dr i = 0`;
* for each touching pair `i ≠ j`: `⟪c_j - c_i, dc_j - dc_i⟫ = (r_i + r_j) (dr_i + dr_j)`.

**Theorem** (`Packing.Optimal.flex_eq_zero`). The only flex of an optimal packing with positive radii
is `0`.

The proof needs neither Farkas' lemma nor KKT theory; it only uses optimality and full locking
(`Packing.Optimal.locked_dir`). Move every disc along the flex for time `τ`
(`Rigid.move`): centre `c_i + τ dc_i`, radius `r_i + τ dr_i`.

1. *The moved discs form a packing for all small `|τ|`, of both signs* (`IsFlex.eventually_moveOK`).
   `Disc.Inside` is linear, so a touched side stays touched exactly. For a touching pair the
   non-overlap slack is a quadratic polynomial in `τ` (`gap_move`); its linear term is the flex
   equation, so the slack equals `τ² (|dc_j - dc_i|² - (dr_i + dr_j)²)`, which is `≥ 0` by
   Cauchy–Schwarz because `|c_j - c_i| = r_i + r_j > 0` (`sq_le_of_touch`). Strict constraints stay
   strict for small `τ`, uniformly since there are finitely many. As a by-product, every contact of the
   moved packing is a contact of `P`.
2. *`dr = 0`* (`Packing.Optimal.flex_dr_eq_zero`). The area at time `τ` is
   `F + 2 τ ∑ rᵢ drᵢ + τ² ∑ drᵢ²`. Optimality at `τ = s` and `τ = -s` gives `2 s² ∑ drᵢ² ≤ 0`.
3. *`dc = 0`*. With `dr = 0` the moved packing `Q` (small `τ > 0`) has the same area, so it is optimal.
   A contact of `Q` between discs `i, j` is a contact of `P`, and there its slack is `τ² |dc_j - dc_i|²`,
   so `dc_j = dc_i`. Suppose `t = dc_{i₀} ≠ 0`. Among the discs with `dc_i = t` take one, `i`, whose
   centre in `Q` is furthest in direction `t`. Every side touched by `i` in `Q` was touched in `P`, so it
   is parallel to `t`. Every disc touching `i` in `Q` moves with velocity `t` too, so it lies behind `i`
   in direction `t`. This contradicts full locking of `Q` in direction `t`.

The counting consequence (`3 n ≤ #contacts`) is in `Modules.Rigidity.Count`.
-/

namespace Malfatti

open Filter Topology Variational

namespace Rigid

/-- The disc `D` moved for time `τ` with centre velocity `a` and radius velocity `δ`:
centre `c + τ a`, radius `r + τ δ`. -/
def move (D : Disc) (a : ℝ × ℝ) (δ τ : ℝ) : Disc := ⟨D.x + τ * a.1, D.y + τ * a.2, D.r + τ * δ⟩

@[simp] lemma move_x (D : Disc) (a : ℝ × ℝ) (δ τ : ℝ) : (move D a δ τ).x = D.x + τ * a.1 := rfl
@[simp] lemma move_y (D : Disc) (a : ℝ × ℝ) (δ τ : ℝ) : (move D a δ τ).y = D.y + τ * a.2 := rfl
@[simp] lemma move_r (D : Disc) (a : ℝ × ℝ) (δ τ : ℝ) : (move D a δ τ).r = D.r + τ * δ := rfl

/-- The side slack moves linearly: `⟪u, c + τ a⟫ + (r + τ δ) = (⟪u, c⟫ + r) + τ (⟪u, a⟫ + δ)`. -/
lemma side_move (u : ℝ × ℝ) (D : Disc) (a : ℝ × ℝ) (δ τ : ℝ) :
    dot u (move D a δ τ).centre + (move D a δ τ).r = (dot u D.centre + D.r) + τ * (dot u a + δ) := by
  simp only [dot, Disc.centre, move]; ring

/-- The non-overlap slack `|c_D - c_E|² - (r_D + r_E)²` of two moved discs is quadratic in `τ`. Its
linear coefficient is twice the linearised contact equation. -/
lemma gap_move (D E : Disc) (a b : ℝ × ℝ) (δ ε τ : ℝ) :
    ((move D a δ τ).x - (move E b ε τ).x) ^ 2 + ((move D a δ τ).y - (move E b ε τ).y) ^ 2
        - ((move D a δ τ).r + (move E b ε τ).r) ^ 2
      = ((D.x - E.x) ^ 2 + (D.y - E.y) ^ 2 - (D.r + E.r) ^ 2)
        + 2 * τ * (((E.x - D.x) * (b.1 - a.1) + (E.y - D.y) * (b.2 - a.2)) - (D.r + E.r) * (δ + ε))
        + τ ^ 2 * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 - (δ + ε) ^ 2) := by
  simp only [move]; ring

/-- **Cauchy–Schwarz at a contact.** If `|w| = R > 0` and `⟪w, (p, q)⟫ = R S`, then `S² ≤ p² + q²`. -/
lemma sq_le_of_touch {wx wy p q R S : ℝ} (hR : 0 < R) (hw : wx ^ 2 + wy ^ 2 = R ^ 2)
    (h : wx * p + wy * q = R * S) : S ^ 2 ≤ p ^ 2 + q ^ 2 := by
  have key : R ^ 2 * (p ^ 2 + q ^ 2 - S ^ 2) = (wx * q - wy * p) ^ 2 := by
    linear_combination (-(p ^ 2 + q ^ 2)) * hw + (wx * p + wy * q + R * S) * h
  have h0 : 0 ≤ R ^ 2 * (p ^ 2 + q ^ 2 - S ^ 2) := key ▸ sq_nonneg _
  have := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < R ^ 2)).1 h0
  linarith

lemma touches_symm {D E : Disc} (h : Touches D E) : Touches E D := by
  unfold Touches at *; linear_combination h

/-- A continuous function that is positive at `0` is positive near `0`. -/
lemma eventually_pos_nhds {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < f τ :=
  (hf.tendsto 0).eventually_const_lt h

end Rigid

namespace Packing

variable {T : Triangle} {n : ℕ}

open Rigid

/-- `(dc, dr)` is a **first-order flex** of `P`: moving centre `i` with velocity `dc i` and radius `i`
with velocity `dr i` keeps every side contact and every disc contact to first order. -/
structure IsFlex (P : Packing T n) (dc : Fin n → ℝ × ℝ) (dr : Fin n → ℝ) : Prop where
  side : ∀ i k, TouchesSide T (P.disc i) k → dot (T.normal k) (dc i) + dr i = 0
  pair : ∀ i j, i ≠ j → Touches (P.disc i) (P.disc j) →
    ((P.disc j).x - (P.disc i).x) * ((dc j).1 - (dc i).1)
      + ((P.disc j).y - (P.disc i).y) * ((dc j).2 - (dc i).2)
      = ((P.disc i).r + (P.disc j).r) * (dr i + dr j)

/-- The discs of `P` moved for time `τ` along `(dc, dr)`. -/
def moved (P : Packing T n) (dc : Fin n → ℝ × ℝ) (dr : Fin n → ℝ) (τ : ℝ) (i : Fin n) : Disc :=
  move (P.disc i) (dc i) (dr i) τ

/-- At time `τ` the moved discs form a packing, and every contact they have is a contact of `P`. -/
structure MoveOK (P : Packing T n) (dc : Fin n → ℝ × ℝ) (dr : Fin n → ℝ) (τ : ℝ) : Prop where
  r_nonneg : ∀ i, 0 ≤ (P.moved dc dr τ i).r
  inside : ∀ i, (P.moved dc dr τ i).Inside T
  noOverlap : ∀ i j, i ≠ j → (P.moved dc dr τ i).NoOverlap (P.moved dc dr τ j)
  side_of : ∀ i k, TouchesSide T (P.moved dc dr τ i) k → TouchesSide T (P.disc i) k
  touch_of : ∀ i j, i ≠ j → Touches (P.moved dc dr τ i) (P.moved dc dr τ j) →
    Touches (P.disc i) (P.disc j)

/-- The moved packing at a time `τ` where it is one. -/
def movedPacking (P : Packing T n) (dc : Fin n → ℝ × ℝ) (dr : Fin n → ℝ) (τ : ℝ)
    (h : P.MoveOK dc dr τ) : Packing T n where
  disc := P.moved dc dr τ
  radius_nonneg := h.r_nonneg
  inside := h.inside
  noOverlap i j hij := h.noOverlap i j hij

lemma area_movedPacking (P : Packing T n) (dc : Fin n → ℝ × ℝ) (dr : Fin n → ℝ) (τ : ℝ)
    (h : P.MoveOK dc dr τ) :
    (P.movedPacking dc dr τ h).area = ∑ i, ((P.disc i).r + τ * dr i) ^ 2 := rfl

/-- **Step 1.** Along a flex of a packing with positive radii, the moved discs form a packing for all
small `|τ|`, with no new contacts. -/
theorem IsFlex.eventually_moveOK {P : Packing T n} {dc : Fin n → ℝ × ℝ} {dr : Fin n → ℝ}
    (hr : ∀ i, 0 < (P.disc i).r) (hv : P.IsFlex dc dr) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), P.MoveOK dc dr τ := by
  -- radii stay non-negative
  have ev_r : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i, 0 ≤ (P.moved dc dr τ i).r := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [eventually_pos_nhds (f := fun τ => (P.disc i).r + τ * dr i) (by fun_prop)
      (by simpa using hr i)] with τ hτ
    exact hτ.le
  -- sides: touched sides stay touched exactly, the others stay strictly slack
  have ev_side : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i k,
      dot (T.normal k) (P.moved dc dr τ i).centre + (P.moved dc dr τ i).r ≤ 1 ∧
      (TouchesSide T (P.moved dc dr τ i) k → TouchesSide T (P.disc i) k) := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    by_cases hk : TouchesSide T (P.disc i) k
    · refine Eventually.of_forall fun τ => ⟨?_, fun _ => hk⟩
      unfold TouchesSide at hk
      simp only [moved, side_move, hk, hv.side i k hk, mul_zero, add_zero, le_refl]
    · have hlt : dot (T.normal k) (P.disc i).centre + (P.disc i).r < 1 :=
        lt_of_le_of_ne (P.inside i k) hk
      filter_upwards [eventually_pos_nhds (f := fun τ => 1 - ((dot (T.normal k) (P.disc i).centre
        + (P.disc i).r) + τ * (dot (T.normal k) (dc i) + dr i))) (by fun_prop)
        (by simp only [zero_mul, add_zero]; linarith)] with τ hτ
      simp only [moved, TouchesSide, side_move] at hτ ⊢
      exact ⟨by linarith, fun h => by linarith⟩
  -- pairs: touching pairs stay non-overlapping by Cauchy–Schwarz, the others stay strictly apart
  have ev_pair : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i j, i ≠ j →
      (P.moved dc dr τ i).NoOverlap (P.moved dc dr τ j) ∧
      (Touches (P.moved dc dr τ i) (P.moved dc dr τ j) → Touches (P.disc i) (P.disc j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun τ h => absurd hij h
    by_cases ht : Touches (P.disc i) (P.disc j)
    · refine Eventually.of_forall fun τ _ => ⟨?_, fun _ => ht⟩
      have hR : 0 < (P.disc i).r + (P.disc j).r := add_pos (hr i) (hr j)
      have hlin := hv.pair i j hij ht
      have hcs : (dr i + dr j) ^ 2 ≤ ((dc j).1 - (dc i).1) ^ 2 + ((dc j).2 - (dc i).2) ^ 2 :=
        sq_le_of_touch hR (by unfold Touches at ht; linear_combination -ht) hlin
      have hg := gap_move (P.disc i) (P.disc j) (dc i) (dc j) (dr i) (dr j) τ
      have h0 : ((P.disc i).x - (P.disc j).x) ^ 2 + ((P.disc i).y - (P.disc j).y) ^ 2
          - ((P.disc i).r + (P.disc j).r) ^ 2 = 0 := by unfold Touches at ht; linarith
      rw [hlin, sub_self, mul_zero, add_zero, h0, zero_add] at hg
      unfold Disc.NoOverlap
      simp only [moved]
      linarith [mul_nonneg (sq_nonneg τ) (sub_nonneg.2 hcs)]
    · have hlt : ((P.disc i).r + (P.disc j).r) ^ 2
          < ((P.disc i).x - (P.disc j).x) ^ 2 + ((P.disc i).y - (P.disc j).y) ^ 2 :=
        lt_of_le_of_ne (P.noOverlap hij) ht
      filter_upwards [eventually_pos_nhds (f := fun τ =>
        ((move (P.disc i) (dc i) (dr i) τ).x - (move (P.disc j) (dc j) (dr j) τ).x) ^ 2
        + ((move (P.disc i) (dc i) (dr i) τ).y - (move (P.disc j) (dc j) (dr j) τ).y) ^ 2
        - ((move (P.disc i) (dc i) (dr i) τ).r + (move (P.disc j) (dc j) (dr j) τ).r) ^ 2)
        (by simp only [move]; fun_prop) (by simp only [move, zero_mul, add_zero]; linarith)]
        with τ hτ
      intro _
      unfold Disc.NoOverlap Touches
      simp only [moved] at hτ ⊢
      exact ⟨by linarith, fun h => by linarith⟩
  filter_upwards [ev_r, ev_side, ev_pair] with τ h1 h2 h3
  exact ⟨h1, fun i k => (h2 i k).1, fun i j hij => (h3 i j hij).1, fun i k => (h2 i k).2,
    fun i j hij => (h3 i j hij).2⟩

/-- Small times of both signs at which the moved discs form a packing. -/
lemma IsFlex.exists_pm {P : Packing T n} {dc : Fin n → ℝ × ℝ} {dr : Fin n → ℝ}
    (hr : ∀ i, 0 < (P.disc i).r) (hv : P.IsFlex dc dr) :
    ∃ s, 0 < s ∧ P.MoveOK dc dr s ∧ P.MoveOK dc dr (-s) := by
  have h := hv.eventually_moveOK hr
  have hneg : ∀ᶠ s in 𝓝 (0 : ℝ), P.MoveOK dc dr (-s) :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h
  have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.MoveOK dc dr s := h.filter_mono nhdsWithin_le_nhds
  have hm : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.MoveOK dc dr (-s) := hneg.filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨h1, h2⟩, hs⟩ :=
    ((hp.and hm).and (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)).exists
  exact ⟨s, hs, h1, h2⟩

/-- **Step 2.** A flex of an optimal packing with positive radii does not change the radii. -/
theorem Optimal.flex_dr_eq_zero {P : Packing T n} (hP : P.Optimal) {dc : Fin n → ℝ × ℝ}
    {dr : Fin n → ℝ} (hr : ∀ i, 0 < (P.disc i).r) (hv : P.IsFlex dc dr) : dr = 0 := by
  obtain ⟨s, hs, h1, h2⟩ := hv.exists_pm hr
  have a1 := hP (P.movedPacking dc dr s h1)
  have a2 := hP (P.movedPacking dc dr (-s) h2)
  rw [area_movedPacking] at a1 a2
  unfold area at a1 a2
  have e : ∑ i, ((P.disc i).r + s * dr i) ^ 2 + ∑ i, ((P.disc i).r + -s * dr i) ^ 2
      = 2 * ∑ i, (P.disc i).r ^ 2 + 2 * s ^ 2 * ∑ i, dr i ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs2 : 0 < 2 * s ^ 2 := by positivity
  have hsum : ∑ i, dr i ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    nlinarith [mul_pos hs2 hpos]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (dr i))).1
    (le_antisymm hsum (Finset.sum_nonneg fun i _ => sq_nonneg (dr i)))
  funext i
  simpa using hz i (Finset.mem_univ i)

/-- **Rigidity of optimal packings.** In an optimal packing whose discs all have positive radius,
every first-order flex is zero: the linearised contact equations have only the trivial solution. -/
theorem Optimal.flex_eq_zero {P : Packing T n} (hP : P.Optimal) {dc : Fin n → ℝ × ℝ}
    {dr : Fin n → ℝ} (hr : ∀ i, 0 < (P.disc i).r) (hv : P.IsFlex dc dr) : dc = 0 ∧ dr = 0 := by
  have hdr := hP.flex_dr_eq_zero hr hv
  subst hdr
  refine ⟨?_, rfl⟩
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, dc i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  set t := dc i₀ with ht_def
  -- a small positive time at which the moved discs form a packing
  have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.MoveOK dc 0 s :=
    (hv.eventually_moveOK hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, hok, hτ⟩ := (hp.and (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)).exists
  set Q := P.movedPacking dc 0 τ hok with hQ_def
  have hQ : Q.Optimal := fun R => (hP R).trans (le_of_eq (by
    rw [hQ_def, area_movedPacking]; unfold area; simp))
  -- the disc moving with velocity `t` that is furthest in direction `t`
  classical
  obtain ⟨i, hiK, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => dc i = t)
    (fun i => (Q.disc i).x * t.1 + (Q.disc i).y * t.2) ⟨i₀, by simp [ht_def]⟩
  have hti : dc i = t := (Finset.mem_filter.1 hiK).2
  have ht0 : t.1 ^ 2 + t.2 ^ 2 ≠ 0 := by
    intro h0
    apply hi₀
    have h1 : t.1 = 0 := by nlinarith [sq_nonneg t.1, sq_nonneg t.2]
    have h2 : t.2 = 0 := by nlinarith [sq_nonneg t.1, sq_nonneg t.2]
    exact Prod.ext h1 h2
  rcases hQ.locked_dir i t ht0 with ⟨k, hk, hpos⟩ | ⟨j, hji, hj, hpos⟩
  · -- a touched side of `Q` was touched in `P`, hence is parallel to `t`
    have h := hv.side i k (hok.side_of i k hk)
    rw [hti] at h
    simp only [Pi.zero_apply, add_zero] at h
    linarith
  · -- a touching disc of `Q` moves with velocity `t`, hence lies behind `i`
    have hold := hok.touch_of i j (Ne.symm hji) hj
    have hlin := hv.pair i j (Ne.symm hji) hold
    have hg := gap_move (P.disc i) (P.disc j) (dc i) (dc j) 0 0 τ
    simp only [Pi.zero_apply, add_zero, mul_zero] at hlin
    have hjQ : Touches (move (P.disc i) (dc i) 0 τ) (move (P.disc j) (dc j) 0 τ) := by
      simpa [Q, movedPacking, moved] using hj
    unfold Touches at hold hjQ
    have hsq : τ ^ 2 * (((dc j).1 - (dc i).1) ^ 2 + ((dc j).2 - (dc i).2) ^ 2) = 0 := by
      have e : ((P.disc j).x - (P.disc i).x) * ((dc j).1 - (dc i).1)
          + ((P.disc j).y - (P.disc i).y) * ((dc j).2 - (dc i).2) = 0 := hlin
      nlinarith [hg, e, hold, hjQ]
    have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
    have hd := (mul_eq_zero.1 hsq).resolve_left hτ2
    have s1 := sq_nonneg ((dc j).1 - (dc i).1)
    have s2 := sq_nonneg ((dc j).2 - (dc i).2)
    have e1 : ((dc j).1 - (dc i).1) ^ 2 = 0 := by linarith
    have e2 : ((dc j).2 - (dc i).2) ^ 2 = 0 := by linarith
    have d1 : (dc j).1 = (dc i).1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e1)
    have d2 : (dc j).2 = (dc i).2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e2)
    have hjt : dc j = t := by rw [← hti]; exact Prod.ext d1 d2
    have hle := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjt⟩)
    linarith

end Packing

end Malfatti
