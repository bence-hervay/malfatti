import Modules.Rigidity.Flex

/-!
# Overlapping discs bound an optimal packing

Let `P` be an optimal packing and `E i` other discs, one for each disc of `P`, such that `E i` and `E j` overlap or touch whenever the
discs `i` and `j` of `P` touch, and `E i` reaches every side that the disc `i` touches. Then `∑ rᵢ² ≤ ∑ Rᵢ²`
(`Packing.Optimal.area_le_of_overlap`): the discs `E i` have at least the area of `P`.

Proof: move `P` a little *away* from the discs `E`, `cᵢ + τ (cᵢ - qᵢ)`, `rᵢ + τ (rᵢ - Rᵢ)`. For small `τ > 0` this is a packing, so its
area is at most that of `P`, and to first order this says `∑ rᵢ (rᵢ - Rᵢ) ≤ 0`.

Only some of the discs may move: for the others take `E i = P.disc i`.
-/

namespace Malfatti

open Filter Topology Variational

namespace Rigid

/-- If `|c| = s > 0` and `⟪c, a⟫ ≥ s δ`, then `|c + τ a| ≥ s + τ δ` for `τ ≥ 0`. -/
lemma sq_le_of_moved {x y a b s δ τ : ℝ} (hs : 0 < s) (hc : x ^ 2 + y ^ 2 = s ^ 2) (h : s * δ ≤ x * a + y * b)
    (hτ : 0 ≤ τ) (h0 : 0 ≤ s + τ * δ) : (s + τ * δ) ^ 2 ≤ (x + τ * a) ^ 2 + (y + τ * b) ^ 2 := by
  have h1 : s * (s + τ * δ) ≤ x * (x + τ * a) + y * (y + τ * b) := by nlinarith [mul_le_mul_of_nonneg_left h hτ]
  have h2 : (s * (s + τ * δ)) ^ 2 ≤ (x * (x + τ * a) + y * (y + τ * b)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (x * (x + τ * a) + y * (y + τ * b)) ^ 2 ≤ (x ^ 2 + y ^ 2) * ((x + τ * a) ^ 2 + (y + τ * b) ^ 2) := by
    nlinarith [sq_nonneg (x * (y + τ * b) - y * (x + τ * a))]
  rw [hc] at h3
  have h4 : s ^ 2 * (s + τ * δ) ^ 2 ≤ s ^ 2 * ((x + τ * a) ^ 2 + (y + τ * b) ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- Cauchy–Schwarz for a contact: if `|c| = s` and `|q| ≤ S`, then `⟪c, q⟫ ≤ s S`. -/
lemma dot_le_of_overlap {x y u v s S : ℝ} (hs : 0 < s) (hS : 0 ≤ S) (hc : x ^ 2 + y ^ 2 = s ^ 2)
    (hq : u ^ 2 + v ^ 2 ≤ S ^ 2) : x * u + y * v ≤ s * S := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg (x * v - y * u), mul_le_mul_of_nonneg_left hq (sq_nonneg s)]

end Rigid

namespace Packing

open Rigid

variable {T : Triangle} {n : ℕ}

/-- The discs `E` overlap or touch along every contact of `P` and reach every side that `P` touches there. -/
structure Overlaps (P : Packing T n) (E : Fin n → Disc) : Prop where
  radius_nonneg : ∀ i, 0 ≤ (E i).r
  side : ∀ i k, TouchesSide T (P.disc i) k → 1 ≤ dot (T.normal k) (E i).centre + (E i).r
  pair : ∀ i j, i ≠ j → Touches (P.disc i) (P.disc j) →
    ((E j).x - (E i).x) ^ 2 + ((E j).y - (E i).y) ^ 2 ≤ ((E i).r + (E j).r) ^ 2

/-- For small `τ > 0` the discs of `P`, moved away from `E`, form a packing. -/
theorem Overlaps.eventually_packing {P : Packing T n} {E : Fin n → Disc} (hr : ∀ i, 0 < (P.disc i).r) (hE : P.Overlaps E) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ Q : Packing T n, ∀ i, (Q.disc i).r = (P.disc i).r + τ * ((P.disc i).r - (E i).r) := by
  set dc : Fin n → ℝ × ℝ := fun i => ((P.disc i).x - (E i).x, (P.disc i).y - (E i).y) with hdc
  set dr : Fin n → ℝ := fun i => (P.disc i).r - (E i).r with hdr
  have ev_r : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i, 0 ≤ (P.moved dc dr τ i).r := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [eventually_pos_nhds (f := fun τ => (P.disc i).r + τ * dr i) (by fun_prop) (by simpa using hr i)] with τ hτ
    exact hτ.le
  have ev_side : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < τ → ∀ i, (P.moved dc dr τ i).Inside T := by
    have : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i k, 0 < τ → dot (T.normal k) (P.moved dc dr τ i).centre + (P.moved dc dr τ i).r ≤ 1 := by
      refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
      by_cases hk : TouchesSide T (P.disc i) k
      · refine Eventually.of_forall fun τ hτ => ?_
        have h := hE.side i k hk
        unfold TouchesSide at hk
        have e : dot (T.normal k) (dc i) + dr i = 1 - (dot (T.normal k) (E i).centre + (E i).r) := by
          rw [← hk]; simp only [hdc, hdr, dot, Disc.centre]; ring
        simp only [moved, side_move, hk, e]
        nlinarith
      · have hlt : dot (T.normal k) (P.disc i).centre + (P.disc i).r < 1 := lt_of_le_of_ne (P.inside i k) hk
        filter_upwards [eventually_pos_nhds (f := fun τ => 1 - ((dot (T.normal k) (P.disc i).centre + (P.disc i).r)
          + τ * (dot (T.normal k) (dc i) + dr i))) (by fun_prop) (by simp only [zero_mul, add_zero]; linarith)] with τ hτ _
        simp only [moved, side_move]
        linarith
    filter_upwards [this] with τ h hτ i k using h i k hτ
  have ev_pair : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i j, 0 < τ → i ≠ j → (P.moved dc dr τ i).NoOverlap (P.moved dc dr τ j) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun τ _ h => absurd hij h
    by_cases ht : Touches (P.disc i) (P.disc j)
    · filter_upwards [ev_r] with τ h0 hτ _
      have hs : 0 < (P.disc i).r + (P.disc j).r := add_pos (hr i) (hr j)
      have hc : ((P.disc j).x - (P.disc i).x) ^ 2 + ((P.disc j).y - (P.disc i).y) ^ 2 = ((P.disc i).r + (P.disc j).r) ^ 2 := by
        unfold Touches at ht; linarith
      have hd := dot_le_of_overlap hs (add_nonneg (hE.radius_nonneg i) (hE.radius_nonneg j)) hc (hE.pair i j hij ht)
      have h2 := sq_le_of_moved (a := (dc j).1 - (dc i).1) (b := (dc j).2 - (dc i).2) (δ := dr i + dr j) hs hc
        (by simp only [hdc, hdr]; nlinarith) hτ.le (by have := h0 i; have := h0 j; simp only [moved, move_r] at *; linarith)
      unfold Disc.NoOverlap
      simp only [moved, move_x, move_y, move_r]
      nlinarith [h2]
    · have hlt : ((P.disc i).r + (P.disc j).r) ^ 2 < ((P.disc i).x - (P.disc j).x) ^ 2 + ((P.disc i).y - (P.disc j).y) ^ 2 :=
        lt_of_le_of_ne (P.noOverlap hij) ht
      filter_upwards [eventually_pos_nhds (f := fun τ =>
        ((move (P.disc i) (dc i) (dr i) τ).x - (move (P.disc j) (dc j) (dr j) τ).x) ^ 2
        + ((move (P.disc i) (dc i) (dr i) τ).y - (move (P.disc j) (dc j) (dr j) τ).y) ^ 2
        - ((move (P.disc i) (dc i) (dr i) τ).r + (move (P.disc j) (dc j) (dr j) τ).r) ^ 2)
        (by simp only [move]; fun_prop) (by simp only [move, zero_mul, add_zero]; linarith)] with τ hτ _ _
      unfold Disc.NoOverlap
      simp only [moved] at hτ ⊢
      linarith
  filter_upwards [ev_r.filter_mono nhdsWithin_le_nhds, ev_side.filter_mono nhdsWithin_le_nhds,
    ev_pair.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with τ h1 h2 h3 hτ
  exact ⟨⟨P.moved dc dr τ, h1, h2 hτ, fun i j hij => h3 i j hτ hij⟩, fun i => rfl⟩

/-- **The inequality behind the certificates**, first form: `∑ rᵢ² ≤ ∑ rᵢ Rᵢ`. -/
theorem Optimal.sum_sq_le_of_overlap {P : Packing T n} (hP : P.Optimal) {E : Fin n → Disc} (hr : ∀ i, 0 < (P.disc i).r)
    (hE : P.Overlaps E) : ∑ i, (P.disc i).r ^ 2 ≤ ∑ i, (P.disc i).r * (E i).r := by
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, ⟨Q, hQ⟩, hτ⟩ := ((hE.eventually_packing hr).and self_mem_nhdsWithin).exists
  have hτ : 0 < τ := hτ
  have h := hP Q
  have e : Q.area = P.area + 2 * τ * (∑ i, (P.disc i).r ^ 2 - ∑ i, (P.disc i).r * (E i).r)
      + τ ^ 2 * ∑ i, ((P.disc i).r - (E i).r) ^ 2 := by
    unfold area
    simp only [hQ, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : 0 < 2 * τ * (∑ i, (P.disc i).r ^ 2 - ∑ i, (P.disc i).r * (E i).r) := by
    have := sub_pos.2 hlt; positivity
  have h2 : 0 ≤ τ ^ 2 * ∑ i, ((P.disc i).r - (E i).r) ^ 2 := by positivity
  linarith

/-- Discs that overlap along all contacts of an optimal packing have at least its area. -/
theorem Optimal.area_le_of_overlap {P : Packing T n} (hP : P.Optimal) {E : Fin n → Disc} (hr : ∀ i, 0 < (P.disc i).r)
    (hE : P.Overlaps E) : P.area ≤ ∑ i, (E i).r ^ 2 := by
  have h := hP.sum_sq_le_of_overlap hr hE
  have h2 : 0 ≤ ∑ i, ((P.disc i).r - (E i).r) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : ∑ i, ((P.disc i).r - (E i).r) ^ 2 = ∑ i, (P.disc i).r ^ 2 - 2 * ∑ i, (P.disc i).r * (E i).r + ∑ i, (E i).r ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold area
  linarith

end Packing

end Malfatti

