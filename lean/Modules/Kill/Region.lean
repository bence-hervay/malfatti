import Modules.Kill.Basic

/-!
# Regions with covered boundary: the separation engine

The kill lemma CELL and the separation lemmas for the "K4 minus an edge" patterns are instances of
one Jordan-curve-type fact, which for convex polygons has a short metric proof.

Let `K` be a convex polygon, given by finitely many affine constraints `0 ≤ ⟪n_j, p⟫ + h_j`
(`Kill.Poly`), and suppose its boundary is **covered**: every point of `K` on which some constraint is
tight lies in a *wall* disc of the packing or on a side line of `T` (`Kill.Poly.Covered`). Then for a
disc `E` of the packing that is not a wall:

* **dichotomy** (`Kill.Poly.subset_of_mem`, `Kill.Poly.not_mem_of_not_mem`): if the centre of `E` lies
  in `K`, the whole disc lies in `K`; otherwise no point of the open disc lies in `K`. (A segment from
  a point of `K` to a point outside crosses the boundary of `K`; if the crossing point were in the open
  disc it would be a point of a wall or of a side line inside the open disc.)
* **propagation** (`Kill.Poly.mem_of_touches`): if `E` has its centre in `K` and touches a disc `F` of
  the packing that is not a wall, then `F` has its centre in `K`. (Otherwise the touching point would be
  a boundary point of `K`, hence a point of a wall or a side line shared by `E` and `F`, which
  `Kill.three_common_point`, `Kill.two_common_side_point` exclude.)

Contact patterns are then cut by "regions": once one disc is known to be in `K`, everything it touches
(except the walls) is in `K`, and a disc in `K` touches only sides that `K` reaches.
-/

namespace Malfatti

namespace Kill

open Variational Triangle

/-- A convex polygon `{p | ∀ j, 0 ≤ ⟪n_j, p⟫ + h_j}` with `m` constraints. -/
structure Poly (m : ℕ) where
  n : Fin m → ℝ × ℝ
  h : Fin m → ℝ

namespace Poly

variable {m : ℕ} (K : Poly m)

/-- The value of constraint `j` at `p`. -/
def val (j : Fin m) (p : ℝ × ℝ) : ℝ := dot (K.n j) p + K.h j

/-- `p` lies in the polygon. -/
def Mem (p : ℝ × ℝ) : Prop := ∀ j, 0 ≤ K.val j p

/-- The point `y + t (z - y)` of the segment from `y` to `z`. -/
def seg (y z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (y.1 + t * (z.1 - y.1), y.2 + t * (z.2 - y.2))

lemma val_seg (j : Fin m) (y z : ℝ × ℝ) (t : ℝ) :
    K.val j (seg y z t) = (1 - t) * K.val j y + t * K.val j z := by
  simp only [val, seg, dot]; ring

/-- **Crossing point.** A segment from a point of `K` to a point outside meets the boundary of `K` at a
parameter `t ∈ [0, 1)`. -/
theorem exists_crossing {y z : ℝ × ℝ} (hy : K.Mem y) (hz : ¬ K.Mem z) :
    ∃ t, 0 ≤ t ∧ t < 1 ∧ K.Mem (seg y z t) ∧ ∃ j, K.val j (seg y z t) = 0 := by
  classical
  unfold Mem at hz
  push Not at hz
  set J := Finset.univ.filter fun j => K.val j z < 0 with hJ
  have hJne : J.Nonempty := by
    obtain ⟨j, hj⟩ := hz
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
  let τ : Fin m → ℝ := fun j => K.val j y / (K.val j y - K.val j z)
  obtain ⟨j₀, hj₀J, hj₀⟩ := Finset.exists_min_image J τ hJne
  have hz₀ : K.val j₀ z < 0 := (Finset.mem_filter.1 hj₀J).2
  have hy₀ : 0 ≤ K.val j₀ y := hy j₀
  have hd₀ : 0 < K.val j₀ y - K.val j₀ z := by linarith
  refine ⟨τ j₀, div_nonneg hy₀ hd₀.le, (div_lt_one hd₀).2 (by linarith), fun j => ?_, j₀, ?_⟩
  · rw [val_seg]
    have ht0 : 0 ≤ τ j₀ := div_nonneg hy₀ hd₀.le
    have ht1 : τ j₀ < 1 := (div_lt_one hd₀).2 (by linarith)
    by_cases hj : K.val j z < 0
    · have hle := hj₀ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
      have hdj : 0 < K.val j y - K.val j z := by linarith [hy j]
      -- `τ j₀ ≤ τ j` means `τ j₀ (val y - val z) ≤ val y`
      have : τ j₀ * (K.val j y - K.val j z) ≤ K.val j y := by
        have := mul_le_mul_of_nonneg_right hle hdj.le
        simp only [τ] at this ⊢
        rwa [div_mul_cancel₀ _ hdj.ne'] at this
      nlinarith
    · push Not at hj
      have := hy j
      nlinarith
  · rw [val_seg]
    simp only [τ]
    field_simp
    ring

/-- The squared distance from the centre along a segment from the centre: `|seg c p t - c|² = t² |p - c|²`. -/
lemma sqd_seg_centre (E : Disc) (p : ℝ × ℝ) (t : ℝ) :
    sqd (seg E.centre p t) E = t ^ 2 * sqd p E := by
  simp only [sqd, seg, Disc.centre]; ring

/-- The squared distance to the centre along a segment towards the centre:
`|seg p c t - c|² = (1 - t)² |p - c|²`. -/
lemma sqd_seg_to_centre (E : Disc) (p : ℝ × ℝ) (t : ℝ) :
    sqd (seg p E.centre t) E = (1 - t) ^ 2 * sqd p E := by
  simp only [sqd, seg, Disc.centre]; ring

end Poly

variable {T : Triangle} {n : ℕ}

/-- An *obstacle point* for the walls `W` of a packing: a point of a closed wall disc, or a point on or
beyond a side line. -/
def Obstacle (P : Packing T n) (W : Fin n → Prop) (p : ℝ × ℝ) : Prop :=
  (∃ o, W o ∧ sqd p (P.disc o) ≤ (P.disc o).r ^ 2) ∨ ∃ k, 1 ≤ dot (T.normal k) p

namespace Poly

variable {m : ℕ} (K : Poly m)

/-- The boundary of `K` is covered by the walls `W` and the side lines. -/
def Covered (P : Packing T n) (W : Fin n → Prop) : Prop :=
  ∀ p, K.Mem p → (∃ j, K.val j p = 0) → Obstacle P W p

variable {K} {P : Packing T n} {W : Fin n → Prop}

/-- A non-wall disc of positive radius contains no obstacle point in its interior. -/
lemma not_obstacle (hr : ∀ i, 0 < (P.disc i).r) {e : Fin n} (he : ¬ W e) {p : ℝ × ℝ}
    (hp : sqd p (P.disc e) < (P.disc e).r ^ 2) : ¬ Obstacle P W p := by
  rintro (⟨o, ho, hpo⟩ | ⟨k, hk⟩)
  · have hne : e ≠ o := fun h => he (h ▸ ho)
    exact overlap_of_mem (hr e) (hr o).le hp hpo (P.noOverlap hne)
  · exact absurd hk (not_le.2 (dot_lt_of_mem (P.inside e) (hr e).le hp k))

/-- **Dichotomy, first half.** If the centre of a non-wall disc lies in `K`, so does the whole disc. -/
theorem subset_of_mem (hK : K.Covered P W) (hr : ∀ i, 0 < (P.disc i).r) {e : Fin n} (he : ¬ W e)
    (hc : K.Mem (P.disc e).centre) {p : ℝ × ℝ} (hp : sqd p (P.disc e) ≤ (P.disc e).r ^ 2) :
    K.Mem p := by
  by_contra hpK
  obtain ⟨t, ht0, ht1, hq, j, hj⟩ := K.exists_crossing hc hpK
  apply not_obstacle hr he _ (hK _ hq ⟨j, hj⟩)
  rw [sqd_seg_centre]
  have h0 : 0 ≤ sqd p (P.disc e) := by unfold sqd; positivity
  have hre := hr e
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; simp; positivity
  · have : t ^ 2 < 1 := by nlinarith
    nlinarith

/-- **Dichotomy, second half.** If the centre of a non-wall disc is outside `K`, no point of the open
disc lies in `K`. -/
theorem not_mem_of_not_mem (hK : K.Covered P W) (hr : ∀ i, 0 < (P.disc i).r) {e : Fin n}
    (he : ¬ W e) (hc : ¬ K.Mem (P.disc e).centre) {p : ℝ × ℝ}
    (hp : sqd p (P.disc e) < (P.disc e).r ^ 2) : ¬ K.Mem p := by
  intro hpK
  obtain ⟨t, ht0, ht1, hq, j, hj⟩ := K.exists_crossing hpK hc
  apply not_obstacle hr he _ (hK _ hq ⟨j, hj⟩)
  rw [sqd_seg_to_centre]
  have h0 : 0 ≤ sqd p (P.disc e) := by unfold sqd; positivity
  have : (1 - t) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- The touching point of two touching discs `E`, `F`: `c_E + r_E/(r_E + r_F) (c_F - c_E)`. -/
noncomputable def touchPoint (E F : Disc) : ℝ × ℝ :=
  Poly.seg E.centre F.centre (E.r / (E.r + F.r))

lemma sqd_touchPoint_left {E F : Disc} (hE : 0 < E.r) (hF : 0 < F.r) (ht : Touches E F) :
    sqd (touchPoint E F) E = E.r ^ 2 := by
  unfold touchPoint
  rw [sqd_seg_centre]
  unfold Touches at ht
  unfold sqd
  simp only [Disc.centre]
  have hs : 0 < E.r + F.r := by linarith
  rw [div_pow]
  field_simp
  nlinarith [ht]

lemma sqd_touchPoint_right {E F : Disc} (hE : 0 < E.r) (hF : 0 < F.r) (ht : Touches E F) :
    sqd (touchPoint E F) F = F.r ^ 2 := by
  unfold touchPoint Poly.seg sqd
  unfold Touches at ht
  simp only [Disc.centre]
  have hs : 0 < E.r + F.r := by linarith
  have e1 : E.x + E.r / (E.r + F.r) * (F.x - E.x) - F.x = F.r / (E.r + F.r) * (E.x - F.x) := by
    field_simp; ring
  have e2 : E.y + E.r / (E.r + F.r) * (F.y - E.y) - F.y = F.r / (E.r + F.r) * (E.y - F.y) := by
    field_simp; ring
  rw [e1, e2, mul_pow, mul_pow, ← mul_add, ← ht, div_pow]
  field_simp

/-- **Propagation.** If a non-wall disc `e` has its centre in `K` and touches a non-wall disc `f`, then
`f` has its centre in `K`. -/
theorem mem_of_touches (hK : K.Covered P W) (hr : ∀ i, 0 < (P.disc i).r) {e f : Fin n}
    (he : ¬ W e) (hf : ¬ W f) (hc : K.Mem (P.disc e).centre)
    (ht : Touches (P.disc e) (P.disc f)) : K.Mem (P.disc f).centre := by
  by_contra hfK
  have hef : e ≠ f := by
    rintro rfl
    exact hfK hc
  set q := touchPoint (P.disc e) (P.disc f)
  have hqe := sqd_touchPoint_left (hr e) (hr f) ht
  have hqf := sqd_touchPoint_right (hr e) (hr f) ht
  have hqK : K.Mem q := subset_of_mem hK hr he hc hqe.le
  obtain ⟨t, ht0, ht1, hq, j, hj⟩ := K.exists_crossing hqK hfK
  have hobs := hK _ hq ⟨j, hj⟩
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · -- `t = 0`: the touching point itself is an obstacle point
    have hq0 : seg q (P.disc f).centre t = q := by
      rw [← h0]; simp [seg]
    rw [hq0] at hobs
    rcases hobs with ⟨o, ho, hqo⟩ | ⟨k, hk⟩
    · have hoe : o ≠ e := fun h => he (h ▸ ho)
      have hof : o ≠ f := fun h => hf (h ▸ ho)
      exact three_common_point (hr e) (hr f) (hr o) (P.noOverlap hef) (P.noOverlap hoe.symm)
        (P.noOverlap hof.symm) hqe.le hqf.le hqo
    · exact two_common_side_point (hr e) (hr f) (P.inside e) (P.inside f) (P.noOverlap hef) k
        hqe.le hqf.le hk
  · -- `t > 0`: the crossing point is in the open disc `f`
    apply not_obstacle hr hf _ hobs
    rw [sqd_seg_to_centre, hqf]
    have hrf := hr f
    have h1 : (1 - t) ^ 2 < 1 := by nlinarith
    have := mul_lt_mul_of_pos_right h1 (pow_pos hrf 2)
    linarith

end Poly

end Kill

end Malfatti
