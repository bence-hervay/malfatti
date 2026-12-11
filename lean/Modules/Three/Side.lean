import Modules.Three.Corner
import Modules.Three.IncircleBranch
import Mathlib.Analysis.Real.Sqrt

/-!
# Three discs: the incircle, a corner disc and a side disc (contact pattern C)

Pattern C of `Packing.RigidOptimal.three_cases`: the incircle `I`, a disc touching two sides (a corner
disc in some corner `X`, radius `ρ ≤ t_X²`) and a disc touching one side `m` and `I`. We bound the
area by `greedyArea T 3` using only these contacts and non-overlap (`area_le_of_corner_side`).

**Side discs.** Put `u = u_m` and measure the centre `c` of a disc touching side `m` and `I` in the
frame `(u, u^⊥)`: `⟪u, c⟫ = 1 - r` and `|c| = 1 + r`, so the tangential coordinate `s = u × c` has
`s² = 4 r` (`Triangle.sideDisc_cross_sq`). The disc leans towards corner `m + 2` if `s ≥ 0` and
towards corner `m + 1` if `s ≤ 0`, and staying inside the side through that corner forces
`|s| ≤ 2 t` for that corner's `t` (`side_core`: the slack is `2 t (s - 2t)(2 + t s) ≤ 0`). So the
side disc has radius at most `t_Z²` for the corner `Z` it leans towards.

* `Z ≠ X`: the area is at most `1 + t_X⁴ + t_Z⁴ ≤ G₃`.
* `Z = X`: side `m` is a side of corner `X`, and both discs touch it. Along `m` the corner disc touches
  at tangential coordinate `a (1 - ρ)` with `a = 2t/(1 - t²)` (`cornerScale_mul_sin4`), the side disc at
  `2√r`. Non-overlap reads `4 ρ r ≤ (a (1 - ρ) - 2 √r)²`. In square-root coordinates this is the wedge
  of `wedged_of_noOverlap`, and `wedged_sum_le` with
  `Recursion.cornerTwo_value_le` gives `ρ² + r² ≤ t⁴ + max (t⁸, g²) ≤ G₃ - 1` (`g` the gap radius).

With patterns A, B, D already closed (`melissen_three_of_caseC`), this proves
**`melissen_three : MelissenConjecture 3`** (Zalgaller–Los'), stated in `Results.Three`.

`melissen_four_of_rigidOptimal` records the same reduction for four discs: given `n = 3`, it suffices to
bound rigid optimal packings of four discs.
-/

namespace Malfatti

open Variational Rigid Triangle

/-! ### Coordinates along a side -/

/-- For a unit vector `u`, `|c|² = ⟪u, c⟫² + (u × c)²`. -/
lemma sq_eq_dot_sq_add_cross_sq {u : ℝ × ℝ} (hu : dot u u = 1) (c : ℝ × ℝ) :
    c.1 ^ 2 + c.2 ^ 2 = dot u c ^ 2 + cross u c ^ 2 := by
  simp only [dot, cross] at *
  linear_combination (-(c.1 ^ 2 + c.2 ^ 2)) * hu

/-- For a unit vector `u`, `⟪v, c⟫ = ⟪u, v⟫ ⟪u, c⟫ + (u × v)(u × c)`. -/
lemma dot_eq_of_unit {u : ℝ × ℝ} (hu : dot u u = 1) (v c : ℝ × ℝ) :
    dot v c = dot u v * dot u c + cross u v * cross u c := by
  simp only [dot, cross] at *
  linear_combination (-(v.1 * c.1 + v.2 * c.2)) * hu

/-- Non-overlap in the frame of a unit vector `u`. -/
lemma noOverlap_frame {u : ℝ × ℝ} (hu : dot u u = 1) {D E : Disc} (h : D.NoOverlap E) :
    (D.r + E.r) ^ 2 ≤ (dot u D.centre - dot u E.centre) ^ 2
      + (cross u D.centre - cross u E.centre) ^ 2 := by
  unfold Disc.NoOverlap at h
  have e : (dot u D.centre - dot u E.centre) ^ 2 + (cross u D.centre - cross u E.centre) ^ 2
      = (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2 := by
    simp only [dot, cross, Disc.centre] at hu ⊢
    linear_combination ((D.x - E.x) ^ 2 + (D.y - E.y) ^ 2) * hu
  linarith

/-- **The side-disc inequality.** If `s ≥ 0`, `s² = 4 r` and `cos 4φ (1 - r) + sin 4φ · s + r ≤ 1`
(the disc stays inside the next side), then `s ≤ 2 t`. Clearing denominators the slack is
`2 t (s - 2 t)(2 + t s)`. -/
lemma side_core {t r s : ℝ} (ht0 : 0 < t) (hs : 0 ≤ s) (hs2 : s ^ 2 = 4 * r)
    (h : cos4 t * (1 - r) + sin4 t * s + r ≤ 1) : s ≤ 2 * t := by
  have hB : 0 < (1 + t ^ 2) ^ 2 := by positivity
  have e1 : cos4 t * (1 + t ^ 2) ^ 2 = (1 - t ^ 2) ^ 2 - 4 * t ^ 2 := by
    unfold cos4; field_simp
  have e2 : sin4 t * (1 + t ^ 2) ^ 2 = 4 * t * (1 - t ^ 2) := by
    unfold sin4; field_simp
  have hid : 2 * t * (s - 2 * t) * (2 + t * s)
      = (cos4 t * (1 + t ^ 2) ^ 2) * (1 - r) + (sin4 t * (1 + t ^ 2) ^ 2) * s
        + (r - 1) * (1 + t ^ 2) ^ 2 := by
    rw [e1, e2]; linear_combination (2 * t ^ 2) * hs2
  have hneg : (cos4 t * (1 - r) + sin4 t * s + r - 1) * (1 + t ^ 2) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hB.le
  by_contra hlt
  push Not at hlt
  have : 0 < 2 * t * (s - 2 * t) * (2 + t * s) := by
    have : 0 < 2 + t * s := by positivity
    have : 0 < s - 2 * t := by linarith
    positivity
  nlinarith [hid, hneg]

namespace Triangle

variable (T : Triangle)

/-- A disc touching side `m` and the incircle has tangential coordinate `s = u_m × c` with
`s² = 4 r`. -/
lemma sideDisc_cross_sq {D : Disc} (m : Fin 3) (hm : TouchesSide T D m)
    (hI : (D.r + 1) ^ 2 = D.x ^ 2 + D.y ^ 2) : cross (T.normal m) D.centre ^ 2 = 4 * D.r := by
  have e := sq_eq_dot_sq_add_cross_sq (T.dot_normal_self m) D.centre
  have hd : dot (T.normal m) D.centre = 1 - D.r := by unfold TouchesSide at hm; linarith
  rw [hd] at e
  have e' : D.centre.1 ^ 2 + D.centre.2 ^ 2 = D.x ^ 2 + D.y ^ 2 := rfl
  linear_combination (-1 : ℝ) * e + e' - hI

/-- A side disc leaning towards corner `m + 2` (`s ≥ 0`) has `s ≤ 2 t_{m+2}`. -/
lemma sideDisc_le_next {D : Disc} (m : Fin 3) (hD : D.Inside T) (hm : TouchesSide T D m)
    (hI : (D.r + 1) ^ 2 = D.x ^ 2 + D.y ^ 2) (hs : 0 ≤ cross (T.normal m) D.centre) :
    cross (T.normal m) D.centre ≤ 2 * T.t (m + 2) := by
  have hs2 := T.sideDisc_cross_sq m hm hI
  have hd : dot (T.normal m) D.centre = 1 - D.r := by unfold TouchesSide at hm; linarith
  have hexp := dot_eq_of_unit (T.dot_normal_self m) (T.normal (m + 1)) D.centre
  rw [T.dot_normal_succ m, T.cross_normal_succ m, hd] at hexp
  have hin := hD (m + 1)
  exact side_core (T.pos _) hs hs2 (by linarith)

/-- A side disc leaning towards corner `m + 1` (`s ≤ 0`) has `-s ≤ 2 t_{m+1}`. -/
lemma sideDisc_le_prev {D : Disc} (m : Fin 3) (hD : D.Inside T) (hm : TouchesSide T D m)
    (hI : (D.r + 1) ^ 2 = D.x ^ 2 + D.y ^ 2) (hs : cross (T.normal m) D.centre ≤ 0) :
    -cross (T.normal m) D.centre ≤ 2 * T.t (m + 1) := by
  have hs2 := T.sideDisc_cross_sq m hm hI
  have hd : dot (T.normal m) D.centre = 1 - D.r := by unfold TouchesSide at hm; linarith
  have hexp := dot_eq_of_unit (T.dot_normal_self m) (T.normal (m + 2)) D.centre
  have hc : cross (T.normal m) (T.normal (m + 2)) = -sin4 (T.t (m + 1)) := by
    have h := T.cross_normal_next_corner m
    simp only [cross] at h ⊢
    linarith
  rw [T.dot_normal_opp_prev m, hc, hd] at hexp
  have hin := hD (m + 2)
  exact side_core (T.pos _) (by linarith) (by rw [neg_sq]; exact hs2) (by linarith)

/-- Tangential coordinate of a corner disc along the side `X + 1`. -/
lemma cross_cornerDisc_next (X : Fin 3) (ρ : ℝ) :
    cross (T.normal (X + 1)) (T.cornerDisc X ρ).centre
      = (1 - ρ) * (2 * T.t X) / (1 - T.t X ^ 2) := by
  rw [cross_cornerDisc, ← T.cornerScale_mul_sin4, T.cross_normal_corner]
  simp only [cross]; ring

/-- Tangential coordinate of a corner disc along the side `X + 2`. -/
lemma cross_cornerDisc_prev (X : Fin 3) (ρ : ℝ) :
    cross (T.normal (X + 2)) (T.cornerDisc X ρ).centre
      = -((1 - ρ) * (2 * T.t X) / (1 - T.t X ^ 2)) := by
  rw [cross_cornerDisc, ← T.cornerScale_mul_sin4]
  have h := T.cross_normal_corner X
  simp only [cross] at h ⊢
  linear_combination (-T.cornerScale X ρ) * h

/-- A corner disc that does not overlap the incircle is at most the first chain disc. -/
lemma cornerDisc_le_of_noOverlap_incircle (X : Fin 3) {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (h : (T.cornerDisc X ρ).NoOverlap incircle) : ρ ≤ T.t X ^ 2 := by
  have f := T.same_corner_factor X (ρ := ρ) (ρ' := 1) (by rw [T.cornerDisc_one X]; exact h)
  have ht2 : T.t X ^ 2 < 1 := by have := T.pos X; have := T.lt_one X; nlinarith
  by_contra hlt
  push Not at hlt
  have : T.t X ^ 2 * ρ - 1 < 0 := by nlinarith [T.pos X]
  nlinarith

end Triangle

/-- **The wedge.** A corner disc of radius `ρ ≤ t²` and a side disc of radius `r = q²` (`q ≤ t`) on the
same side, both leaning towards the same corner, with `4 ρ r ≤ (a (1 - ρ) - 2 q)²`
(`a = 2 t/(1 - t²)`, non-overlap), have `ρ² + r² ≤ t⁴ + max (t⁸, g²)`, `g` the gap radius. -/
lemma wedge_core {t ρ r q : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hρ0 : 0 ≤ ρ) (hρt : ρ ≤ t ^ 2)
    (hq0 : 0 ≤ q) (hqt : q ≤ t) (hr : r = q ^ 2)
    (h : 4 * ρ * r ≤ ((1 - ρ) * (2 * t) / (1 - t ^ 2) - 2 * q) ^ 2) :
    ρ ^ 2 + r ^ 2 ≤ t ^ 4 + max (t ^ 8) (Recursion.gapRadius t ^ 2) := by
  set p := Real.sqrt ρ with hp_def
  have hp0 : 0 ≤ p := Real.sqrt_nonneg ρ
  have hpp : p ^ 2 = ρ := Real.sq_sqrt hρ0
  have hpt : p ≤ t := by
    rw [hp_def]
    calc Real.sqrt ρ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hρt
      _ = t := Real.sqrt_sq ht0.le
  have h' : 4 * p ^ 2 * q ^ 2 ≤ (2 * t / (1 - t ^ 2) * (1 - p ^ 2) - 2 * q) ^ 2 := by
    have e : 2 * t / (1 - t ^ 2) * (1 - p ^ 2) = (1 - ρ) * (2 * t) / (1 - t ^ 2) := by
      rw [hpp]; ring
    rw [e, hpp, ← hr]; linarith
  have hw := wedged_of_noOverlap ht0 ht1 hp0 hpt hq0 hqt h'
  have hs := wedged_sum_le ht0 ht1 hp0 hpt hq0 hqt hw
  have eρ : ρ ^ 2 = p ^ 4 := by rw [← hpp]; ring
  have er : r ^ 2 = q ^ 4 := by rw [hr]; ring
  have eg : Recursion.gapRadius t ^ 2 = (t / (1 + t)) ^ 4 := by
    unfold Recursion.gapRadius; rw [div_pow, div_pow]; ring
  rw [eρ, er, eg]
  rcases hs with hs | hs
  · have := le_max_left (t ^ 8) ((t / (1 + t)) ^ 4); linarith
  · have := le_max_right (t ^ 8) ((t / (1 + t)) ^ 4); linarith

namespace Packing

variable {T : Triangle}

/-- **Pattern C.** The incircle, a disc touching two sides, and a disc touching some side and the
incircle have total area at most `greedyArea T 3`. -/
theorem area_le_of_corner_side {P : Packing T 3} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (hI : P.disc i = incircle) (hj : (P.sidesOf j).card = 2) {m : Fin 3}
    (hkm : TouchesSide T (P.disc k) m) (hki : Touches (P.disc k) (P.disc i)) :
    P.area ≤ greedyArea T 3 := by
  set ρ := (P.disc j).r with hρ_def
  set r := (P.disc k).r with hr_def
  obtain ⟨X, hX⟩ := P.exists_eq_cornerDisc_of_card_sidesOf hj
  rw [← hρ_def] at hX
  have hρ0 : 0 ≤ ρ := P.radius_nonneg j
  have hρ1 : ρ ≤ 1 := Disc.radius_le_one (P.inside j)
  have hr0 : 0 ≤ r := P.radius_nonneg k
  have hIj : (T.cornerDisc X ρ).NoOverlap incircle := by
    rw [← hX, ← hI]; exact P.noOverlap hij.symm
  have hρt := T.cornerDisc_le_of_noOverlap_incircle X hρ1 hIj
  have harea : P.area = 1 + ρ ^ 2 + r ^ 2 := by
    rw [P.area_three hij hjk hik, hI, ← hρ_def, ← hr_def]; simp [incircle]
  have hkI : ((P.disc k).r + 1) ^ 2 = (P.disc k).x ^ 2 + (P.disc k).y ^ 2 := by
    have := hki; rw [hI] at this; unfold Touches at this; simpa [incircle] using this
  have hjk' : (P.disc j).NoOverlap (P.disc k) := P.noOverlap hjk
  set s := cross (T.normal m) (P.disc k).centre with hs_def
  have hs2 : s ^ 2 = 4 * r := T.sideDisc_cross_sq m hkm hkI
  have hdk : dot (T.normal m) (P.disc k).centre = 1 - r := by
    unfold TouchesSide at hkm; linarith
  have hframe := noOverlap_frame (T.dot_normal_self m) hjk'
  rw [hdk, ← hs_def] at hframe
  rw [harea]
  have hX4 : ρ ^ 2 ≤ T.t X ^ 4 := by
    have := pow_le_pow_left₀ hρ0 hρt 2; rw [← pow_mul] at this; simpa using this
  -- the two possible leanings of the side disc
  rcases le_total 0 s with hs | hs
  · -- leaning towards corner `m + 2`, with `q = s / 2 ≤ t_{m+2}`
    have hsZ := T.sideDisc_le_next m (P.inside k) hkm hkI hs
    rw [← hs_def] at hsZ
    by_cases hZ : m + 2 = X
    · -- the same corner: a wedge along side `m = X + 1`
      have hm : m = X + 1 := by rw [← hZ, fin3_add_two_add_one]
      subst hm
      rw [hX, T.dot_cornerDisc_next, T.cross_cornerDisc_next] at hframe
      simp only [cornerDisc_r] at hframe
      rw [← hr_def] at hframe
      rw [← hZ] at hsZ
      simp only [fin3_add_one_add_two] at hsZ
      have h4 : 4 * ρ * r ≤ ((1 - ρ) * (2 * T.t X) / (1 - T.t X ^ 2) - 2 * (s / 2)) ^ 2 := by
        have e : 2 * (s / 2) = s := by ring
        rw [e]; nlinarith [hframe]
      have hw := wedge_core (T.pos X) (T.lt_one X) hρ0 hρt (by linarith : 0 ≤ s / 2)
        (by linarith) (by nlinarith : r = (s / 2) ^ 2) h4
      have hG := Recursion.cornerTwo_value_le T X
      linarith
    · -- different corners
      have hr : r ≤ T.t (m + 2) ^ 2 := by nlinarith
      have q2 : r ^ 2 ≤ T.t (m + 2) ^ 4 := by
        have := pow_le_pow_left₀ hr0 hr 2; rw [← pow_mul] at this; simpa using this
      have hG := one_add_two_le_greedyArea T (Ne.symm hZ)
      linarith
  · -- leaning towards corner `m + 1`, with `q = -s / 2 ≤ t_{m+1}`
    have hsZ := T.sideDisc_le_prev m (P.inside k) hkm hkI hs
    rw [← hs_def] at hsZ
    by_cases hZ : m + 1 = X
    · -- the same corner: a wedge along side `m = X + 2`
      have hm : m = X + 2 := by rw [← hZ, fin3_add_one_add_two]
      subst hm
      rw [hX, T.dot_cornerDisc_prev, T.cross_cornerDisc_prev] at hframe
      simp only [cornerDisc_r] at hframe
      rw [← hr_def] at hframe
      rw [← hZ] at hsZ
      simp only [fin3_add_two_add_one] at hsZ
      have h4 : 4 * ρ * r ≤ ((1 - ρ) * (2 * T.t X) / (1 - T.t X ^ 2) - 2 * (-s / 2)) ^ 2 := by
        have e : ((1 - ρ) * (2 * T.t X) / (1 - T.t X ^ 2) - 2 * (-s / 2)) ^ 2
            = (-((1 - ρ) * (2 * T.t X) / (1 - T.t X ^ 2)) - s) ^ 2 := by ring
        rw [e]; nlinarith [hframe]
      have hw := wedge_core (T.pos X) (T.lt_one X) hρ0 hρt (by linarith : 0 ≤ -s / 2)
        (by linarith) (by nlinarith : r = (-s / 2) ^ 2) h4
      have hG := Recursion.cornerTwo_value_le T X
      linarith
    · have hr : r ≤ T.t (m + 1) ^ 2 := by nlinarith
      have q2 : r ^ 2 ≤ T.t (m + 1) ^ 4 := by
        have := pow_le_pow_left₀ hr0 hr 2; rw [← pow_mul] at this; simpa using this
      have hG := one_add_two_le_greedyArea T (Ne.symm hZ)
      linarith

/-- Pattern C in the form of `melissen_three_of_caseC`. -/
theorem area_le_of_caseC {P : Packing T 3} (ht : ∀ i j, i ≠ j → Touches (P.disc i) (P.disc j))
    {i j : Fin 3} (hij : i ≠ j) (hI : P.disc i = incircle) (hj : (P.sidesOf j).card = 2)
    (hk : ∀ k, k ≠ i → k ≠ j → (P.sidesOf k).card = 1) : P.area ≤ greedyArea T 3 := by
  obtain ⟨k, hik, hjk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
    clear hk hj hI; revert i j; decide
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1 (hk k hik.symm hjk.symm)
  have hkm : TouchesSide T (P.disc k) m := mem_sidesOf.1 (hm ▸ Finset.mem_singleton_self m)
  exact area_le_of_corner_side hij hjk hik hI hj hkm (ht k i hik.symm)

end Packing

/-- **`n = 4` reduces to `n = 3` and rigid optimal packings of four discs**: optimal, positive radii,
locked, infinitesimally rigid, with `s + d ≥ 12` contacts (`Packing.RigidOptimal`). -/
theorem melissen_four_of_rigidOptimal (h3 : MelissenConjecture 3)
    (h : ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal → P.area ≤ greedyArea T 4) :
    MelissenConjecture 4 :=
  melissen_four_of_rigid h3 h

end Malfatti
