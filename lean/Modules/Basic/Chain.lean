import Definitions.Greedy
import Modules.Basic.Incircle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

/-!
# Corner chains and chain packings

Corner `i` of the normalised triangle lies between sides `i + 1` and `i + 2`. The disc of radius `ρ`
inscribed in that corner (tangent to both sides) has its centre on the bisector, at
`κ • (u (i+1) + u (i+2))` with `κ = (1 - ρ) / (2 cos² (2 φᵢ))`. For `ρ = 1` this is the incircle.

The chain in corner `i` is the sequence of such discs with radii `t_i ^ (2j)`, `j = 0, 1, 2, …`
(`j = 0` is the incircle). Consecutive discs touch, because the ratio `t_i²` is exactly
`(1 - sin (Xᵢ/2)) / (1 + sin (Xᵢ/2))`.

The **chain packing** with allocation `m` keeps the incircle and the first `m i` chain discs of every
corner `i`. Discs of one chain do not overlap along the bisector, and discs of different corners are
separated by the line through the incentre and a touching point of the incircle. Its area is
`chainArea T m = 1 + ∑ᵢ ∑_{j=1}^{m i} t_i^(4j)` (`chainPacking_area`; `chainArea` is defined in
`Definitions.Greedy`).
-/

namespace Malfatti

namespace Triangle

variable (T : Triangle)

/-! ### Index arithmetic in `Fin 3` and the angles between normals -/

lemma fin3_add_one_add_one (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
lemma fin3_add_one_add_two (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> rfl
lemma fin3_add_two_add_one (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl
lemma fin3_add_two_add_two (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl

lemma fin3_ne_cases {i i' : Fin 3} (h : i ≠ i') : i' = i + 1 ∨ i = i' + 1 := by
  fin_cases i <;> fin_cases i' <;> simp_all

lemma dot_comm (p q : ℝ × ℝ) : dot p q = dot q p := by unfold dot; ring

/-- The two sides through corner `i` meet the incircle at normals `4 φᵢ` apart. -/
lemma dot_normal_corner (i : Fin 3) : dot (T.normal (i + 1)) (T.normal (i + 2)) = cos4 (T.t i) := by
  have h := T.dot_normal_succ (i + 1)
  rwa [fin3_add_one_add_one, fin3_add_one_add_two] at h

lemma dot_normal_opp_next (i : Fin 3) : dot (T.normal i) (T.normal (i + 1)) = cos4 (T.t (i + 2)) :=
  T.dot_normal_succ i

lemma dot_normal_opp_prev (i : Fin 3) : dot (T.normal i) (T.normal (i + 2)) = cos4 (T.t (i + 1)) := by
  have h := T.dot_normal_succ (i + 2)
  rw [fin3_add_two_add_one, fin3_add_two_add_two] at h
  rw [dot_comm]; exact h

lemma cross_normal_corner (i : Fin 3) :
    cross (T.normal (i + 1)) (T.normal (i + 2)) = sin4 (T.t i) := by
  have h := T.cross_normal_succ (i + 1)
  rwa [fin3_add_one_add_one, fin3_add_one_add_two] at h

lemma cross_normal_next_corner (i : Fin 3) :
    cross (T.normal (i + 2)) (T.normal i) = sin4 (T.t (i + 1)) := by
  have h := T.cross_normal_succ (i + 2)
  rwa [fin3_add_two_add_one, fin3_add_two_add_two] at h

/-- In a triangle `cos (4 φ_b) + cos (4 φ_c) ≤ 1 + cos (4 φ_a)`: the corner discs stay on the inner side
of the opposite side. Equivalent to `φ_a ≤ π/4`, i.e. to `t_a ≤ 1`. -/
lemma cos4_add_cos4_le (a b c : ℝ) (h : a * b + b * c + c * a = 1) (ha0 : 0 < a) (ha : a < 1)
    (hb : 0 < b) (hc : 0 < c) : cos4 b + cos4 c ≤ 1 + cos4 a := by
  rw [← cos4_add_of_rel a b c h]
  have e : 1 + (cos4 b * cos4 c - sin4 b * sin4 c) - (cos4 b + cos4 c)
      = 16 * b * c * (4 * b * c - (1 - b ^ 2) * (1 - c ^ 2)) / ((1 + b ^ 2) ^ 2 * (1 + c ^ 2) ^ 2) := by
    unfold cos4 sin4; field_simp; ring
  have hbc : 1 - b * c < b + c := by nlinarith
  have hbc0 : 0 ≤ 1 - b * c := by nlinarith
  have key : 0 ≤ 4 * b * c - (1 - b ^ 2) * (1 - c ^ 2) := by nlinarith
  have : 0 ≤ 16 * b * c * (4 * b * c - (1 - b ^ 2) * (1 - c ^ 2)) / ((1 + b ^ 2) ^ 2 * (1 + c ^ 2) ^ 2) := by
    positivity
  linarith

/-! ### Discs inscribed in a corner -/

/-- Position of the centre of the radius-`ρ` disc in corner `i` along `u (i+1) + u (i+2)`. -/
noncomputable def cornerScale (i : Fin 3) (ρ : ℝ) : ℝ := (1 - ρ) / (2 * cos2 (T.t i) ^ 2)

/-- The disc of radius `ρ` inscribed in corner `i`, i.e. tangent to sides `i + 1` and `i + 2`. -/
noncomputable def cornerDisc (i : Fin 3) (ρ : ℝ) : Disc where
  x := T.cornerScale i ρ * ((T.normal (i + 1)).1 + (T.normal (i + 2)).1)
  y := T.cornerScale i ρ * ((T.normal (i + 1)).2 + (T.normal (i + 2)).2)
  r := ρ

@[simp] lemma cornerDisc_r (i : Fin 3) (ρ : ℝ) : (T.cornerDisc i ρ).r = ρ := rfl

/-- The `j`-th disc of the chain in corner `i`, radius `t_i ^ (2 j)`; `j = 0` is the incircle. -/
noncomputable def chainDisc (i : Fin 3) (j : ℕ) : Disc := T.cornerDisc i (T.t i ^ (2 * j))

/-- The incircle: unit disc centred at the origin. -/
def incircle : Disc := ⟨0, 0, 1⟩

lemma cornerDisc_one (i : Fin 3) : T.cornerDisc i 1 = incircle := by
  simp [cornerDisc, cornerScale, incircle]

lemma dot_cornerDisc (p : ℝ × ℝ) (i : Fin 3) (ρ : ℝ) :
    dot p (T.cornerDisc i ρ).centre
      = T.cornerScale i ρ * (dot p (T.normal (i + 1)) + dot p (T.normal (i + 2))) := by
  simp only [dot, cornerDisc, Disc.centre]; ring

lemma cornerScale_mul (i : Fin 3) (ρ : ℝ) :
    T.cornerScale i ρ * (1 + cos4 (T.t i)) = 1 - ρ := by
  have hc := cos2_pos (T.pos i) (T.lt_one i)
  rw [cos4_eq, cornerScale]
  field_simp
  ring

lemma cornerScale_nonneg (i : Fin 3) {ρ : ℝ} (hρ : ρ ≤ 1) : 0 ≤ T.cornerScale i ρ := by
  have hc := cos2_pos (T.pos i) (T.lt_one i)
  unfold cornerScale
  apply div_nonneg <;> nlinarith

/-- A corner disc of radius at most `1` lies in the triangle (it touches sides `i+1` and `i+2`). -/
lemma cornerDisc_inside (i : Fin 3) {ρ : ℝ} (hρ : ρ ≤ 1) : (T.cornerDisc i ρ).Inside T := by
  have hκ := T.cornerScale_nonneg i hρ
  have hκ1 := T.cornerScale_mul i ρ
  intro s
  have hs : s = i ∨ s = i + 1 ∨ s = i + 2 := by fin_cases i <;> fin_cases s <;> decide
  rcases hs with rfl | rfl | rfl
  · -- the side opposite the corner
    rw [dot_cornerDisc, T.dot_normal_opp_next, T.dot_normal_opp_prev]
    have hle := cos4_add_cos4_le (T.t s) (T.t (s + 1)) (T.t (s + 2))
      (by have := T.angle_sum; fin_cases s <;> simp at this ⊢ <;> linarith)
      (T.pos s) (T.lt_one s) (T.pos _) (T.pos _)
    show T.cornerScale s ρ * (cos4 (T.t (s + 2)) + cos4 (T.t (s + 1))) + ρ ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hle hκ]
  · -- side `i + 1`: tangent
    rw [dot_cornerDisc, T.dot_normal_self, T.dot_normal_corner]
    show T.cornerScale i ρ * (1 + cos4 (T.t i)) + ρ ≤ 1
    linarith
  · -- side `i + 2`: tangent
    rw [dot_cornerDisc, T.dot_normal_self, dot_comm, T.dot_normal_corner]
    show T.cornerScale i ρ * (cos4 (T.t i) + 1) + ρ ≤ 1
    linarith

/-! ### Apartness -/

/-- `|u (i+1) + u (i+2)|² = 4 cos² (2 φᵢ)`. -/
lemma bisector_sq (i : Fin 3) :
    ((T.normal (i + 1)).1 + (T.normal (i + 2)).1) ^ 2 + ((T.normal (i + 1)).2 + (T.normal (i + 2)).2) ^ 2
      = 4 * cos2 (T.t i) ^ 2 := by
  have h1 := T.dot_normal_self (i + 1)
  have h2 := T.dot_normal_self (i + 2)
  have h12 := T.dot_normal_corner i
  have hc := cos4_eq (T.t i)
  simp only [dot] at h1 h2 h12
  linear_combination h1 + h2 + 2 * h12 + 2 * hc

/-- Two discs inscribed in the same corner are apart when the smaller radius is at most `t²` times
the larger one. Their centres lie on the bisector. -/
lemma cornerDisc_noOverlap (i : Fin 3) {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ') (h : ρ' ≤ T.t i ^ 2 * ρ) :
    (T.cornerDisc i ρ).NoOverlap (T.cornerDisc i ρ') := by
  have hw := T.bisector_sq i
  have ht0 := T.pos i
  have ht1 := T.lt_one i
  have h1t : 0 < 1 - T.t i ^ 2 := by nlinarith
  -- squared distance of the centres, along the bisector
  have e2 : (T.cornerScale i ρ - T.cornerScale i ρ') ^ 2 * (4 * cos2 (T.t i) ^ 2)
      = (ρ - ρ') ^ 2 * (1 + T.t i ^ 2) ^ 2 / (1 - T.t i ^ 2) ^ 2 := by
    have : 1 - T.t i ^ 2 ≠ 0 := h1t.ne'
    unfold cornerScale cos2; field_simp; ring
  have hρ : 0 ≤ ρ := by
    by_contra hc
    nlinarith [mul_neg_of_pos_of_neg (pow_pos ht0 2) (lt_of_not_ge hc)]
  have hA : 0 ≤ (ρ + ρ') * (1 - T.t i ^ 2) := mul_nonneg (by linarith) h1t.le
  have hAB : (ρ + ρ') * (1 - T.t i ^ 2) ≤ (ρ - ρ') * (1 + T.t i ^ 2) := by nlinarith
  have hsq := pow_le_pow_left₀ hA hAB 2
  unfold Disc.NoOverlap cornerDisc
  simp only
  calc (ρ + ρ') ^ 2 ≤ (ρ - ρ') ^ 2 * (1 + T.t i ^ 2) ^ 2 / (1 - T.t i ^ 2) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [hsq]
    _ = (T.cornerScale i ρ - T.cornerScale i ρ') ^ 2 * (4 * cos2 (T.t i) ^ 2) := e2.symm
    _ = _ := by rw [← hw]; ring

/-- A corner disc of radius `ρ ≤ t²` is at least `ρ` away from the two lines joining the incentre to
the touching points of its sides. -/
lemma le_cornerScale_mul_sin4 (j : Fin 3) {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ T.t j ^ 2) :
    ρ ≤ T.cornerScale j ρ * sin4 (T.t j) := by
  have ht0 := T.pos j
  have ht1 := T.lt_one j
  have h1t : 0 < 1 - T.t j ^ 2 := by nlinarith
  have e : T.cornerScale j ρ * sin4 (T.t j) = (1 - ρ) * (2 * T.t j) / (1 - T.t j ^ 2) := by
    have : 1 - T.t j ^ 2 ≠ 0 := h1t.ne'
    unfold cornerScale cos2 sin4; field_simp; ring
  rw [e, le_div_iff₀ h1t]
  nlinarith [mul_le_mul_of_nonneg_right h (by nlinarith : (0 : ℝ) ≤ 1 + 2 * T.t j - T.t j ^ 2),
    mul_pos (mul_pos (by linarith : (0 : ℝ) < 1 - T.t j) (by linarith : (0 : ℝ) < 1 + T.t j))
      (by linarith : (0 : ℝ) < 2 - T.t j)]

/-- Discs in corners `i` and `i + 1`, each of radius at most `t²` of its corner, are apart. They are
separated by the line through the incentre and the touching point on their common side `i + 2`. -/
lemma cornerDisc_noOverlap_next (i : Fin 3) {ρ ρ' : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ T.t i ^ 2)
    (hρ0' : 0 ≤ ρ') (hρ' : ρ' ≤ T.t (i + 1) ^ 2) :
    (T.cornerDisc i ρ).NoOverlap (T.cornerDisc (i + 1) ρ') := by
  set n : ℝ × ℝ := (-(T.normal (i + 2)).2, (T.normal (i + 2)).1) with hn_def
  have dot_n : ∀ v, dot n v = cross (T.normal (i + 2)) v := fun v => by
    simp only [dot, cross, n]; ring
  have hn : dot n n = 1 := by
    have := T.dot_normal_self (i + 2); simp only [dot, n] at this ⊢; linarith
  have hself : cross (T.normal (i + 2)) (T.normal (i + 2)) = 0 := by simp only [cross]; ring
  have hswap : cross (T.normal (i + 2)) (T.normal (i + 1))
      = - cross (T.normal (i + 1)) (T.normal (i + 2)) := by simp only [cross]; ring
  have k := T.le_cornerScale_mul_sin4 i hρ0 hρ
  have k' := T.le_cornerScale_mul_sin4 (i + 1) hρ0' hρ'
  apply Disc.NoOverlap.symm
  apply Disc.noOverlap_of_separated n hn 0 _ _ hρ0' hρ0
  · rw [dot_cornerDisc, dot_n, dot_n, fin3_add_one_add_one, fin3_add_one_add_two, hself,
      T.cross_normal_next_corner, cornerDisc_r]
    linarith
  · rw [dot_cornerDisc, dot_n, dot_n, hswap, hself, T.cross_normal_corner, cornerDisc_r]
    linarith

/-! ### Chain discs -/

lemma chainDisc_r (i : Fin 3) (j : ℕ) : (T.chainDisc i j).r = T.t i ^ (2 * j) := rfl

lemma chain_r_le_sq (i : Fin 3) (j : ℕ) : T.t i ^ (2 * (j + 1)) ≤ T.t i ^ 2 := by
  have := pow_le_pow_of_le_one (T.pos i).le (T.lt_one i).le (by omega : 2 ≤ 2 * (j + 1))
  simpa using this

lemma chain_step (i : Fin 3) {j j' : ℕ} (h : j < j') :
    T.t i ^ (2 * (j' + 1)) ≤ T.t i ^ 2 * T.t i ^ (2 * (j + 1)) := by
  rw [← pow_add]
  exact pow_le_pow_of_le_one (T.pos i).le (T.lt_one i).le (by omega)

end Triangle

/-! ### Chain packings -/

/-- Index type of the chain packing with `m i` chain discs in corner `i`: `none` is the incircle and
`some ⟨i, j⟩` is disc number `j + 1` of the chain in corner `i`. -/
abbrev ChainIndex (m : Fin 3 → ℕ) := Option (Σ i : Fin 3, Fin (m i))

lemma card_chainIndex (m : Fin 3 → ℕ) : Fintype.card (ChainIndex m) = ∑ i, m i + 1 := by
  simp

/-- The discs of the chain packing. -/
noncomputable def chainDiscs (T : Triangle) (m : Fin 3 → ℕ) : ChainIndex m → Disc
  | none => Triangle.incircle
  | some ⟨i, j⟩ => T.chainDisc i (j + 1)

lemma chainDiscs_radius_nonneg (T : Triangle) (m : Fin 3 → ℕ) :
    ∀ x, 0 ≤ (chainDiscs T m x).r := by
  rintro (_ | ⟨i, j⟩)
  · simp [chainDiscs, Triangle.incircle]
  · exact pow_nonneg (T.pos i).le _

lemma chainDiscs_inside (T : Triangle) (m : Fin 3 → ℕ) : ∀ x, (chainDiscs T m x).Inside T := by
  rintro (_ | ⟨i, j⟩)
  · show Triangle.incircle.Inside T
    rw [← T.cornerDisc_one 0]; exact T.cornerDisc_inside 0 le_rfl
  · exact T.cornerDisc_inside i (pow_le_one₀ (T.pos i).le (T.lt_one i).le)

lemma chainDiscs_noOverlap (T : Triangle) (m : Fin 3 → ℕ) :
    Pairwise fun x y => (chainDiscs T m x).NoOverlap (chainDiscs T m y) := by
  rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) hne
  · exact absurd rfl hne
  · show Triangle.incircle.NoOverlap (T.chainDisc i' (j' + 1))
    rw [← T.cornerDisc_one i']
    exact T.cornerDisc_noOverlap i' (pow_nonneg (T.pos i').le _) (by simpa using T.chain_r_le_sq i' j')
  · show (T.chainDisc i (j + 1)).NoOverlap Triangle.incircle
    rw [← T.cornerDisc_one i]
    exact (T.cornerDisc_noOverlap i (pow_nonneg (T.pos i).le _)
      (by simpa using T.chain_r_le_sq i j)).symm
  · show (T.chainDisc i (j + 1)).NoOverlap (T.chainDisc i' (j' + 1))
    by_cases hii : i = i'
    · subst hii
      have hjj : (j : ℕ) ≠ j' := fun h => hne (by rw [Fin.ext h])
      rcases Nat.lt_or_gt_of_ne hjj with h | h
      · exact T.cornerDisc_noOverlap i (pow_nonneg (T.pos i).le _) (T.chain_step i h)
      · exact (T.cornerDisc_noOverlap i (pow_nonneg (T.pos i).le _) (T.chain_step i h)).symm
    · rcases Triangle.fin3_ne_cases hii with rfl | rfl
      · exact T.cornerDisc_noOverlap_next i (pow_nonneg (T.pos i).le _) (T.chain_r_le_sq i j)
          (pow_nonneg (T.pos _).le _) (T.chain_r_le_sq _ j')
      · exact (T.cornerDisc_noOverlap_next i' (pow_nonneg (T.pos i').le _) (T.chain_r_le_sq i' j')
          (pow_nonneg (T.pos _).le _) (T.chain_r_le_sq _ j)).symm

/-- The chain packing: the incircle plus the first `m i` discs of the chain in each corner `i`,
as a packing of `n = ∑ m i + 1` discs. -/
noncomputable def chainPacking (T : Triangle) (m : Fin 3 → ℕ) {n : ℕ} (hn : ∑ i, m i + 1 = n) :
    Packing T n :=
  Packing.ofEquiv (Fintype.equivFinOfCardEq (by rw [card_chainIndex, hn])) (chainDiscs T m)
    (chainDiscs_radius_nonneg T m) (chainDiscs_inside T m) (chainDiscs_noOverlap T m)

theorem chainPacking_area (T : Triangle) (m : Fin 3 → ℕ) {n : ℕ} (hn : ∑ i, m i + 1 = n) :
    (chainPacking T m hn).area = chainArea T m := by
  rw [chainPacking, Packing.area_ofEquiv]
  simp only [chainArea, Fintype.sum_option, Fintype.sum_sigma]
  congr 1
  · simp [chainDiscs, Triangle.incircle]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [chainDiscs, Triangle.chainDisc_r]
    ring

end Malfatti
