import Modules.Three.Cases
import Modules.Comparison.MalfattiUnique

/-!
# Three discs: three corner discs (contact pattern D)

Pattern D of `Packing.RigidOptimal.three_cases`: every disc touches exactly two sides, so every disc
is a corner disc, and all pairs touch. This file shows that such packings have area at most
`greedyArea T 3`, and so reduces Melissen's conjecture for three discs to pattern C alone
(`melissen_three_of_caseC`).

* **Three different corners** (`area_lt_of_three_corners`): pairwise touching corner discs in the
  three corners are the Malfatti circles (`eq_malfattiRadius_of_touch`), which lose to greedy
  (`goldberg`).
* **At most two corners** (`area_le_of_two_one`, `area_le_of_same_corner_three`; only
  non-overlap is used). In one corner the radii of non-overlapping discs drop by the factor `t²`
  (`same_corner_factor`). If all three are in corner `c` the area is at most `1 + t⁴ + t⁸`. If two are
  in corner `X` (the larger of radius `ρ`) and one, of radius `σ`, in corner `Y`, then the area is at
  most `(1 + p⁴) ρ² + σ²` with `p = t_X`, and `(ρ, σ)` lies below the chord
  `(1 - q²) ρ + (1 - p²) σ ≤ 1 - p² q²` (`chord_next`, `q = t_Y`). On that polygon the convex
  function `(1 + p⁴) ρ² + σ²` is at most its value at a vertex: `1 + p⁴ + p⁸` (two discs in corner `X`)
  or `1 + p⁴ + q⁴` (one in each corner), both greedy candidates (`chain_chord_bound`).
-/

namespace Malfatti

open Variational Rigid

/-- **Convexity on the chord polygon.** If `0 ≤ ρ, σ ≤ 1` and `(1 - q²) ρ + (1 - p²) σ ≤ 1 - p² q²`,
then `(1 + p⁴) ρ² + σ²` is at most `1 + p⁴ + p⁸` or at most `1 + p⁴ + q⁴`. For `ρ ≤ p²` this is clear;
for `ρ = p² + λ (1 - p²)` with `0 ≤ λ ≤ 1` the chord gives `σ ≤ (1 - λ) + λ q²`, and convexity of `x²`
bounds the area by `(1 - λ)(1 + p⁴ + p⁸) + λ (1 + p⁴ + q⁴)`. -/
lemma chain_chord_bound {p q ρ σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hch : (1 - q ^ 2) * ρ + (1 - p ^ 2) * σ ≤ 1 - p ^ 2 * q ^ 2) :
    (1 + p ^ 4) * ρ ^ 2 + σ ^ 2 ≤ 1 + p ^ 4 + p ^ 8 ∨
      (1 + p ^ 4) * ρ ^ 2 + σ ^ 2 ≤ 1 + p ^ 4 + q ^ 4 := by
  have hp2 : 0 < p ^ 2 := by positivity
  have hu : 0 < 1 - p ^ 2 := by nlinarith
  have hv : 0 < 1 - q ^ 2 := by nlinarith
  have hA : 0 < 1 + p ^ 4 := by positivity
  by_cases hρp : ρ ≤ p ^ 2
  · left
    have h1 : ρ ^ 2 ≤ (p ^ 2) ^ 2 := pow_le_pow_left₀ hρ0 hρp 2
    have h2 : σ ^ 2 ≤ 1 := by nlinarith
    have h3 : (1 + p ^ 4) * ρ ^ 2 ≤ (1 + p ^ 4) * (p ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h1 hA.le
    nlinarith
  · push Not at hρp
    -- `ρ = p² + l (1 - p²)` with `0 ≤ l ≤ 1`
    set l := (ρ - p ^ 2) / (1 - p ^ 2) with hl_def
    have hρl : ρ = p ^ 2 + l * (1 - p ^ 2) := by rw [hl_def]; field_simp; ring
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hu.le
    have hl1 : l ≤ 1 := by rw [hl_def, div_le_one hu]; linarith
    -- the chord in terms of `l`
    have hσl : σ ≤ (1 - l) + l * q ^ 2 := by
      have : (1 - p ^ 2) * σ ≤ (1 - p ^ 2) * ((1 - l) + l * q ^ 2) := by
        rw [hρl] at hch; nlinarith
      exact le_of_mul_le_mul_left this hu
    -- convexity of `x²` along the two edges
    have j1 : ρ ^ 2 ≤ (1 - l) * p ^ 4 + l := by
      have e : (1 - l) * p ^ 4 + l - ρ ^ 2 = l * (1 - l) * (1 - p ^ 2) ^ 2 := by rw [hρl]; ring
      have : 0 ≤ l * (1 - l) * (1 - p ^ 2) ^ 2 :=
        mul_nonneg (mul_nonneg hl0 (by linarith)) (sq_nonneg _)
      linarith
    have j2 : σ ^ 2 ≤ (1 - l) + l * q ^ 4 := by
      have hm : 0 ≤ (1 - l) + l * q ^ 2 := by nlinarith
      have h1 : σ ^ 2 ≤ ((1 - l) + l * q ^ 2) ^ 2 := pow_le_pow_left₀ hσ0 hσl 2
      have e : (1 - l) + l * q ^ 4 - ((1 - l) + l * q ^ 2) ^ 2 = l * (1 - l) * (1 - q ^ 2) ^ 2 := by
        ring
      have : 0 ≤ l * (1 - l) * (1 - q ^ 2) ^ 2 :=
        mul_nonneg (mul_nonneg hl0 (by linarith)) (sq_nonneg _)
      linarith
    have key : (1 + p ^ 4) * ρ ^ 2 + σ ^ 2
        ≤ (1 - l) * (1 + p ^ 4 + p ^ 8) + l * (1 + p ^ 4 + q ^ 4) := by
      have := mul_le_mul_of_nonneg_left j1 hA.le
      nlinarith
    rcases le_total (1 + p ^ 4 + p ^ 8) (1 + p ^ 4 + q ^ 4) with h | h
    · right; nlinarith
    · left; nlinarith

namespace Triangle

variable (T : Triangle)

/-- **The chord for corner discs.** Non-overlapping corner discs in corners `i` and `i + 1`, with
radii at most `1`, satisfy `(1 - q²) ρ + (1 - p²) ρ' ≤ 1 - p² q²` (`p = tᵢ`, `q = t_{i+1}`). -/
lemma chord_next (i : Fin 3) {ρ ρ' : ℝ} (hρ1 : ρ ≤ 1) (hρ'1 : ρ' ≤ 1)
    (h : (T.cornerDisc i ρ).NoOverlap (T.cornerDisc (i + 1) ρ')) :
    (1 - T.t (i + 1) ^ 2) * ρ + (1 - T.t i ^ 2) * ρ' ≤ 1 - T.t i ^ 2 * T.t (i + 1) ^ 2 := by
  set p := T.t i with hp
  set q := T.t (i + 1) with hq
  have hp0 : 0 < p := T.pos i
  have hp1 : p < 1 := T.lt_one i
  have hq0 : 0 < q := T.pos (i + 1)
  have hq1 : q < 1 := T.lt_one (i + 1)
  apply chord hp0 hp1 hq0 hq1 hρ1 hρ'1
  unfold Disc.NoOverlap at h
  rw [T.cornerDisc_dist_sq_next, cornerDisc_r, cornerDisc_r, T.cornerScale_mul_sin4,
    T.cornerScale_mul_sin4] at h
  rw [← hp, ← hq] at h
  have hB : 0 < 1 - p ^ 2 := by nlinarith
  have hA : 0 < 1 - q ^ 2 := by nlinarith
  have hd : ((1 - ρ) * (2 * p) / (1 - p ^ 2) + (1 - ρ') * (2 * q) / (1 - q ^ 2))
      * ((1 - p ^ 2) * (1 - q ^ 2))
      = 2 * p * (1 - q ^ 2) * (1 - ρ) + 2 * q * (1 - p ^ 2) * (1 - ρ') := by
    field_simp
  rw [← hd]
  have h4 : 4 * ρ * ρ' ≤ ((1 - ρ) * (2 * p) / (1 - p ^ 2) + (1 - ρ') * (2 * q) / (1 - q ^ 2)) ^ 2 := by
    nlinarith
  convert mul_le_mul_of_nonneg_right h4 (sq_nonneg ((1 - p ^ 2) * (1 - q ^ 2))) using 1
  ring

/-- The chord for corner discs in any two different corners `X ≠ Y`. -/
lemma chord_of_ne {X Y : Fin 3} (hXY : X ≠ Y) {ρ σ : ℝ} (hρ1 : ρ ≤ 1) (hσ1 : σ ≤ 1)
    (h : (T.cornerDisc X ρ).NoOverlap (T.cornerDisc Y σ)) :
    (1 - T.t Y ^ 2) * ρ + (1 - T.t X ^ 2) * σ ≤ 1 - T.t X ^ 2 * T.t Y ^ 2 := by
  rcases fin3_ne_cases hXY with rfl | rfl
  · exact T.chord_next X hρ1 hσ1 h
  · have := T.chord_next Y hσ1 hρ1 h.symm
    linarith

end Triangle

namespace Packing

variable {T : Triangle}

/-- A chain of three: if `M ≤ s L` and `m ≤ s M` with `L ≤ 1`, then `L² + M² + m² ≤ 1 + s² + s⁴`. -/
lemma chain_three_sq {s L M m : ℝ} (hs0 : 0 ≤ s) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (hM0 : 0 ≤ M) (hm0 : 0 ≤ m) (hM : M ≤ s * L) (hm : m ≤ s * M) :
    L ^ 2 + M ^ 2 + m ^ 2 ≤ 1 + s ^ 2 + s ^ 4 := by
  have hMs : M ≤ s := hM.trans (mul_le_of_le_one_right hs0 hL1)
  have hms : m ≤ s ^ 2 := hm.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hMs hs0)
  have q1 : L ^ 2 ≤ 1 := by nlinarith
  have q2 : M ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hM0 hMs 2
  have q3 : m ^ 2 ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ hm0 hms 2
  have e : (s ^ 2) ^ 2 = s ^ 4 := by ring
  linarith

/-- **Three radii, pairwise in ratio at most `s`.** If for each pair one of `a, b, c ∈ [0, 1]` is at
most `s` times the other, then `a² + b² + c² ≤ 1 + s² + s⁴`. (Every tournament on three vertices has
a Hamiltonian path, which is a chain of three.) -/
lemma sum_sq_le_of_pairs {s a b c : ℝ} (hs0 : 0 ≤ s) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hab : b ≤ s * a ∨ a ≤ s * b) (hac : c ≤ s * a ∨ a ≤ s * c) (hbc : c ≤ s * b ∨ b ≤ s * c) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ 1 + s ^ 2 + s ^ 4 := by
  rcases hab with hab | hab <;> rcases hac with hac | hac <;> rcases hbc with hbc | hbc
  all_goals first
    | linarith [chain_three_sq hs0 ha0 ha1 hb0 hc0 ‹b ≤ s * a› ‹c ≤ s * b›]
    | linarith [chain_three_sq hs0 ha0 ha1 hc0 hb0 ‹c ≤ s * a› ‹b ≤ s * c›]
    | linarith [chain_three_sq hs0 hb0 hb1 ha0 hc0 ‹a ≤ s * b› ‹c ≤ s * a›]
    | linarith [chain_three_sq hs0 hb0 hb1 hc0 ha0 ‹c ≤ s * b› ‹a ≤ s * c›]
    | linarith [chain_three_sq hs0 hc0 hc1 ha0 hb0 ‹a ≤ s * c› ‹b ≤ s * a›]
    | linarith [chain_three_sq hs0 hc0 hc1 hb0 ha0 ‹b ≤ s * c› ‹a ≤ s * b›]

/-- Of two non-overlapping corner discs in one corner, one has radius at most `t²` times the other. -/
lemma same_corner_le (T : Triangle) (c : Fin 3) {ρ ρ' : ℝ}
    (h : (T.cornerDisc c ρ).NoOverlap (T.cornerDisc c ρ')) :
    ρ' ≤ T.t c ^ 2 * ρ ∨ ρ ≤ T.t c ^ 2 * ρ' := by
  have f := T.same_corner_factor c h
  rcases le_or_gt ρ' (T.t c ^ 2 * ρ) with h1 | h1
  · exact Or.inl h1
  · right
    by_contra h2; push Not at h2
    have := mul_neg_of_neg_of_pos (sub_neg.2 h1) (sub_pos.2 h2)
    linarith

/-- **Three corner discs in one corner** have area at most `1 + t⁴ + t⁸ ≤ greedyArea T 3`. -/
theorem area_le_of_same_corner_three {P : Packing T 3} (c : Fin 3)
    (h : ∀ i, P.disc i = T.cornerDisc c (P.disc i).r) : P.area ≤ greedyArea T 3 := by
  have hG := Recursion.double_le T c
  set t := T.t c with ht_def
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have r0 := fun i => P.radius_nonneg i
  have r1 := fun i => Disc.radius_le_one (P.inside i)
  have pair : ∀ i j, i ≠ j →
      (P.disc j).r ≤ t ^ 2 * (P.disc i).r ∨ (P.disc i).r ≤ t ^ 2 * (P.disc j).r := fun i j hij => by
    have hno : (P.disc i).NoOverlap (P.disc j) := P.noOverlap hij
    rw [h i, h j] at hno
    exact same_corner_le T c hno
  have harea : P.area = (P.disc 0).r ^ 2 + (P.disc 1).r ^ 2 + (P.disc 2).r ^ 2 :=
    P.area_three (by decide) (by decide) (by decide)
  rw [harea]
  have := sum_sq_le_of_pairs ht2 (r0 0) (r1 0) (r0 1) (r1 1) (r0 2) (r1 2)
    (pair 0 1 (by decide)) (pair 0 2 (by decide)) (pair 1 2 (by decide))
  have e : 1 + (t ^ 2) ^ 2 + (t ^ 2) ^ 4 = 1 + t ^ 4 + t ^ 8 := by ring
  linarith

/-- **Two discs in one corner, one in another.** Discs `a`, `b` in corner `X` and `d` in corner
`Y ≠ X` (non-overlapping) have area at most `greedyArea T 3`. -/
theorem area_le_of_two_one {P : Packing T 3} {a b d : Fin 3} (hab : a ≠ b) (hbd : b ≠ d)
    (had : a ≠ d) {X Y : Fin 3} (hXY : X ≠ Y) (ha : P.disc a = T.cornerDisc X (P.disc a).r)
    (hb : P.disc b = T.cornerDisc X (P.disc b).r) (hd : P.disc d = T.cornerDisc Y (P.disc d).r) :
    P.area ≤ greedyArea T 3 := by
  set p := T.t X with hp_def
  set q := T.t Y with hq_def
  have hp0 : 0 < p := T.pos X
  have hp1 : p < 1 := T.lt_one X
  have hq0 : 0 < q := T.pos Y
  have hq1 : q < 1 := T.lt_one Y
  have hG1 := Recursion.double_le T X
  have hG2 := one_add_two_le_greedyArea T hXY
  rw [← hp_def] at hG1 hG2
  rw [← hq_def] at hG2
  -- the larger disc `ρ` of corner `X`, the smaller `ρ' ≤ p² ρ`, and `σ` in corner `Y`
  have key : ∀ ρ ρ' σ : ℝ, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ ρ' → 0 ≤ σ → σ ≤ 1 → ρ' ≤ p ^ 2 * ρ →
      (T.cornerDisc X ρ).NoOverlap (T.cornerDisc Y σ) → ρ ^ 2 + ρ' ^ 2 + σ ^ 2 ≤ greedyArea T 3 := by
    intro ρ ρ' σ hρ0 hρ1 hρ'0 hσ0 hσ1 hρ' hno
    have hch := T.chord_of_ne hXY hρ1 hσ1 hno
    rw [← hp_def, ← hq_def] at hch
    have hb := chain_chord_bound hp0 hp1 hq0 hq1 hρ0 hρ1 hσ0 hσ1 hch
    have h1 : ρ' ^ 2 ≤ (p ^ 2 * ρ) ^ 2 := pow_le_pow_left₀ hρ'0 hρ' 2
    have e : (p ^ 2 * ρ) ^ 2 = p ^ 4 * ρ ^ 2 := by ring
    rcases hb with hb | hb <;> nlinarith
  have harea := P.area_three hab hbd had
  have r0 := fun i => P.radius_nonneg i
  have r1 := fun i => Disc.radius_le_one (P.inside i)
  have hab' : (P.disc a).NoOverlap (P.disc b) := P.noOverlap hab
  rw [ha, hb] at hab'
  rw [harea]
  rcases same_corner_le T X hab' with h | h
  · have hno : (P.disc a).NoOverlap (P.disc d) := P.noOverlap had
    rw [ha, hd] at hno
    exact key _ _ _ (r0 a) (r1 a) (r0 b) (r0 d) (r1 d) h hno
  · have hno : (P.disc b).NoOverlap (P.disc d) := P.noOverlap hbd
    rw [hb, hd] at hno
    have := key _ _ _ (r0 b) (r1 b) (r0 a) (r0 d) (r1 d) h hno
    linarith

/-- **Three pairwise touching corner discs in three different corners** are the Malfatti circles,
so their area is less than `greedyArea T 3` (Goldberg). -/
theorem area_lt_of_three_corners {P : Packing T 3} (c : Fin 3 → Fin 3) (hc : Function.Injective c)
    (h : ∀ i, P.disc i = T.cornerDisc (c i) (P.disc i).r)
    (ht : ∀ i j, i ≠ j → Touches (P.disc i) (P.disc j)) : P.area < greedyArea T 3 := by
  let e := Equiv.ofBijective c (Finite.injective_iff_bijective.1 hc)
  set ρ : Fin 3 → ℝ := fun m => (P.disc (e.symm m)).r with hρ_def
  have hdisc : ∀ m, P.disc (e.symm m) = T.cornerDisc m (ρ m) := fun m => by
    have h1 := h (e.symm m)
    have h2 : c (e.symm m) = m := e.apply_symm_apply m
    rw [h2] at h1
    exact h1
  have htouch : ∀ m, ((T.cornerDisc m (ρ m)).x - (T.cornerDisc (m + 1) (ρ (m + 1))).x) ^ 2
      + ((T.cornerDisc m (ρ m)).y - (T.cornerDisc (m + 1) (ρ (m + 1))).y) ^ 2
      = (ρ m + ρ (m + 1)) ^ 2 := fun m => by
    have hm : m ≠ m + 1 := by revert m; decide
    have h1 := ht _ _ (e.symm.injective.ne hm)
    rw [hdisc, hdisc] at h1
    unfold Touches at h1
    simp only [Triangle.cornerDisc_r] at h1
    linarith
  have hm := eq_malfattiRadius_of_touch T ρ (fun m => P.radius_nonneg _)
    (fun m => Disc.radius_le_one (P.inside _)) htouch
  have harea : P.area = (malfattiPacking T).area := by
    unfold Packing.area
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := hm m
    simp only [hρ_def] at this
    simp [malfattiPacking, this]
  rw [harea]
  exact goldberg T

/-- **Pattern D.** Three pairwise touching discs, each touching exactly two sides, have area at most
`greedyArea T 3`. -/
theorem area_le_of_caseD {P : Packing T 3} (ht : ∀ i j, i ≠ j → Touches (P.disc i) (P.disc j))
    (h2 : ∀ i, (P.sidesOf i).card = 2) : P.area ≤ greedyArea T 3 := by
  choose c hc using fun i => P.exists_eq_cornerDisc_of_card_sidesOf (h2 i)
  by_cases hinj : Function.Injective c
  · exact (area_lt_of_three_corners c hinj hc ht).le
  · obtain ⟨a, b, hab, hcab⟩ : ∃ a b, a ≠ b ∧ c a = c b := by
      by_contra hne
      push Not at hne
      exact hinj fun a b hcab => by_contra fun hab => hne a b hab hcab
    obtain ⟨d, had, hbd⟩ : ∃ d, a ≠ d ∧ b ≠ d := by
      clear hcab; revert a b; decide
    by_cases hcd : c d = c a
    · refine area_le_of_same_corner_three (c a) fun i => ?_
      rcases fin3_eq_of_ne hab hbd had i with rfl | rfl | rfl
      · exact hc i
      · rw [hcab]; exact hc i
      · rw [← hcd]; exact hc i
    · have hb := hc b
      rw [← hcab] at hb
      exact area_le_of_two_one hab hbd had (Ne.symm hcd) (hc a) hb (hc d)

end Packing

/-- **Melissen's conjecture for three discs, reduced to `n = 2` and contact pattern C**: the incircle, a
disc touching two sides and a disc touching one side, pairwise touching (contact type 3.02). Patterns A,
B and D are closed. -/
theorem melissen_three_of_caseC (h2 : MelissenConjecture 2)
    (hC : ∀ (T : Triangle) (P : Packing T 3), P.RigidOptimal →
      (∀ i j, i ≠ j → Touches (P.disc i) (P.disc j)) → ∀ i j, i ≠ j →
      P.disc i = Triangle.incircle → (P.sidesOf j).card = 2 →
      (∀ k, k ≠ i → k ≠ j → (P.sidesOf k).card = 1) → P.area ≤ greedyArea T 3) :
    MelissenConjecture 3 :=
  melissen_three_of_cases h2 hC fun _ _ _ ht hs => Packing.area_le_of_caseD ht hs

end Malfatti
