import Modules.General.GasketTree
import Modules.Rigidity.CornerDiscs

/-!
# The Apollonian gasket of a triangle

Start from the three sides and put the inscribed disc into every gap between three mutually touching nodes
(sides or discs). The first disc is the incircle. The next ones are

* in the gap between two sides and disc `j` of the chain in their corner: disc `j + 1` of the chain;
* in the gap between a side and the chain discs `j` and `j + 1` (`Triangle.rootGap i b j`, where `b` says
  which of the two sides at corner `i`): the discs below this gap, one for every list `p` of steps
  (`TriGap.below`).

`GasketLabel` names all of them, `GasketLabel.disc T` gives the disc, and `Gasket T` is the set of these
discs.

**Results**
* `Gasket.r_pos`, `Gasket.inside`: the discs have positive radius and lie in the triangle.
* `GasketLabel.disc_noOverlap`, `Gasket.eq_or_noOverlap`: different labels give discs that do not overlap.
* `ExplicitLabel`: the incircle, the chain discs of radius `t^(2(j+1))` and the first disc of radius
  `(t^(j+1) / (1 + t))²` in every root gap. Different labels can be packed together
  (`ExplicitLabel.exists_packing`).

**Why discs of different root gaps do not overlap.** They are separated by a line:
* different corners: the line through the incentre and the touching point of the common side
  (`Triangle.InSector`);
* the two sides of one corner: the bisector (`Triangle.rootGap_outside_bisector`);
* different `j` on one side: the perpendicular to the side at the touching point of a chain disc
  (`Triangle.rootGap_outside_before`, `Triangle.rootGap_outside_after`).
Each time it is enough to check the finitely many inequalities `TriGap.Outside` for the root gap.
-/

namespace Malfatti

open Triangle LVec TriGap

namespace Triangle

variable (T : Triangle)

/-! ### The frame of a side at a corner -/

/-- The two sides at corner `i`: side `i + 1` for `false`, side `i + 2` for `true`. -/
def cornerSide (i : Fin 3) : Bool → Fin 3
  | false => i + 1
  | true => i + 2

/-- The unit vector along side `cornerSide i b`, pointing towards corner `i`. -/
noncomputable def along (i : Fin 3) : Bool → ℝ × ℝ
  | false => (-(T.normal (i + 1)).2, (T.normal (i + 1)).1)
  | true => ((T.normal (i + 2)).2, -(T.normal (i + 2)).1)

/-- The distance `tan (2 φᵢ) = 2 t / (1 - t²)` from corner `i` to the touching points of the incircle. -/
noncomputable def tangentLength (i : Fin 3) : ℝ := 2 * T.t i / (1 - T.t i ^ 2)

lemma one_sub_sq_pos (i : Fin 3) : 0 < 1 - T.t i ^ 2 := by nlinarith [T.pos i, T.lt_one i]

lemma tangentLength_mul (i : Fin 3) : T.tangentLength i * (1 - T.t i ^ 2) = 2 * T.t i :=
  div_mul_cancel₀ _ (T.one_sub_sq_pos i).ne'

lemma tangentLength_pos (i : Fin 3) : 0 < T.tangentLength i :=
  div_pos (by linarith [T.pos i]) (T.one_sub_sq_pos i)

lemma t_le_tangentLength (i : Fin 3) : T.t i ≤ T.tangentLength i := by
  nlinarith [T.tangentLength_mul i, T.tangentLength_pos i, T.pos i, sq_nonneg (T.t i)]

lemma along_self (i : Fin 3) (b : Bool) : dot (T.along i b) (T.along i b) = 1 := by
  cases b
  · have := T.dot_normal_self (i + 1); simp only [dot, along] at this ⊢; linarith
  · have := T.dot_normal_self (i + 2); simp only [dot, along] at this ⊢; linarith

lemma normal_along (i : Fin 3) (b : Bool) : dot (T.normal (cornerSide i b)) (T.along i b) = 0 := by
  cases b <;> simp only [dot, along, cornerSide] <;> ring

/-- The other side at the corner, in the frame of side `b`: the normal is turned by `4 φᵢ`. -/
lemma normal_other (i : Fin 3) (b : Bool) :
    (T.normal (cornerSide i !b)).1
        = cos4 (T.t i) * (T.normal (cornerSide i b)).1 + sin4 (T.t i) * (T.along i b).1 ∧
      (T.normal (cornerSide i !b)).2
        = cos4 (T.t i) * (T.normal (cornerSide i b)).2 + sin4 (T.t i) * (T.along i b).2 := by
  have h1 := T.dot_normal_self (i + 1)
  have h2 := T.dot_normal_self (i + 2)
  have hd := T.dot_normal_corner i
  have hc := T.cross_normal_corner i
  simp only [dot, cross] at h1 h2 hd hc
  cases b <;> simp only [cornerSide, along, Bool.not_false, Bool.not_true, ← hd, ← hc] <;> constructor
  · linear_combination (-(T.normal (i + 2)).1) * h1
  · linear_combination (-(T.normal (i + 2)).2) * h1
  · linear_combination (-(T.normal (i + 1)).1) * h2
  · linear_combination (-(T.normal (i + 1)).2) * h2

/-- The direction of the other side at the corner, in the frame of side `b`. -/
lemma along_other (i : Fin 3) (b : Bool) :
    (T.along i !b).1
        = sin4 (T.t i) * (T.normal (cornerSide i b)).1 - cos4 (T.t i) * (T.along i b).1 ∧
      (T.along i !b).2
        = sin4 (T.t i) * (T.normal (cornerSide i b)).2 - cos4 (T.t i) * (T.along i b).2 := by
  obtain ⟨e1, e2⟩ := T.normal_other i b
  cases b <;> simp only [cornerSide, along, Bool.not_false, Bool.not_true] at e1 e2 ⊢ <;> rw [e1, e2] <;>
    constructor <;> ring

/-- The centre of the corner disc of radius `ρ`, in the frame of either side at the corner. -/
lemma cornerDisc_frame (i : Fin 3) (b : Bool) (ρ : ℝ) :
    (T.cornerDisc i ρ).x = (1 - ρ) * ((T.normal (cornerSide i b)).1 + T.tangentLength i * (T.along i b).1) ∧
    (T.cornerDisc i ρ).y
      = (1 - ρ) * ((T.normal (cornerSide i b)).2 + T.tangentLength i * (T.along i b).2) := by
  have h1 := T.cornerScale_mul i ρ
  have h2 : T.cornerScale i ρ * sin4 (T.t i) = (1 - ρ) * T.tangentLength i := by
    have := (T.one_sub_sq_pos i).ne'
    unfold cornerScale cos2 sin4 tangentLength; field_simp; ring
  obtain ⟨e1, e2⟩ := T.normal_other i b
  cases b <;> simp only [cornerSide, along, Bool.not_false, Bool.not_true] at e1 e2 ⊢ <;>
    simp only [cornerDisc] <;> rw [e1, e2] <;> constructor
  · linear_combination (T.normal (i + 1)).1 * h1 - (T.normal (i + 1)).2 * h2
  · linear_combination (T.normal (i + 1)).2 * h1 + (T.normal (i + 1)).1 * h2
  · linear_combination (T.normal (i + 2)).1 * h1 + (T.normal (i + 2)).2 * h2
  · linear_combination (T.normal (i + 2)).2 * h1 - (T.normal (i + 2)).1 * h2

lemma normal_dot_cornerDisc (i : Fin 3) (b : Bool) (ρ : ℝ) :
    dot (T.normal (cornerSide i b)) (T.cornerDisc i ρ).centre = 1 - ρ := by
  cases b
  · exact T.dot_cornerDisc_next i ρ
  · exact T.dot_cornerDisc_prev i ρ

lemma along_dot_cornerDisc (i : Fin 3) (b : Bool) (ρ : ℝ) :
    dot (T.along i b) (T.cornerDisc i ρ).centre = T.tangentLength i * (1 - ρ) := by
  obtain ⟨e1, e2⟩ := T.cornerDisc_frame i b ρ
  have h1 := T.along_self i b
  have h2 := T.normal_along i b
  simp only [dot, Disc.centre] at h1 h2 ⊢
  rw [e1, e2]
  linear_combination (1 - ρ) * h2 + (1 - ρ) * T.tangentLength i * h1

/-- The unit normal of the bisector at corner `i` that points to side `cornerSide i b`:
`sin (2 φ) u - cos (2 φ) e` in the frame of that side. -/
noncomputable def bisectorNormal (i : Fin 3) (b : Bool) : ℝ × ℝ :=
  (2 * T.t i / (1 + T.t i ^ 2) * (T.normal (cornerSide i b)).1 - cos2 (T.t i) * (T.along i b).1,
    2 * T.t i / (1 + T.t i ^ 2) * (T.normal (cornerSide i b)).2 - cos2 (T.t i) * (T.along i b).2)

lemma bisectorNormal_self (i : Fin 3) (b : Bool) :
    dot (T.bisectorNormal i b) (T.bisectorNormal i b) = 1 := by
  have h1 := T.along_self i b
  have h2 := T.normal_along i b
  have h3 := T.dot_normal_self (cornerSide i b)
  have h4 : (2 * T.t i / (1 + T.t i ^ 2)) ^ 2 + cos2 (T.t i) ^ 2 = 1 := by
    unfold cos2; field_simp; ring
  simp only [dot, bisectorNormal] at h1 h2 h3 ⊢
  linear_combination (2 * T.t i / (1 + T.t i ^ 2)) ^ 2 * h3 + cos2 (T.t i) ^ 2 * h1
    - 2 * (2 * T.t i / (1 + T.t i ^ 2)) * cos2 (T.t i) * h2 + h4

lemma bisectorNormal_not (i : Fin 3) (b : Bool) : T.bisectorNormal i (!b) = -T.bisectorNormal i b := by
  obtain ⟨e1, e2⟩ := T.normal_other i b
  obtain ⟨f1, f2⟩ := T.along_other i b
  have h1 : 2 * T.t i / (1 + T.t i ^ 2) * cos4 (T.t i) - cos2 (T.t i) * sin4 (T.t i)
      = -(2 * T.t i / (1 + T.t i ^ 2)) := by unfold cos2 cos4 sin4; field_simp; ring
  have h2 : 2 * T.t i / (1 + T.t i ^ 2) * sin4 (T.t i) + cos2 (T.t i) * cos4 (T.t i)
      = cos2 (T.t i) := by unfold cos2 cos4 sin4; field_simp; ring
  simp only [bisectorNormal, e1, e2, f1, f2, Prod.neg_mk, Prod.mk.injEq]
  constructor
  · linear_combination (T.normal (cornerSide i b)).1 * h1 + (T.along i b).1 * h2
  · linear_combination (T.normal (cornerSide i b)).2 * h1 + (T.along i b).2 * h2

/-- Corner discs have their centres on the bisector. -/
lemma bisectorNormal_dot_cornerDisc (i : Fin 3) (b : Bool) (ρ : ℝ) :
    dot (T.bisectorNormal i b) (T.cornerDisc i ρ).centre = 0 := by
  have h1 := T.normal_dot_cornerDisc i b ρ
  have h2 := T.along_dot_cornerDisc i b ρ
  have h3 : 2 * T.t i / (1 + T.t i ^ 2) = cos2 (T.t i) * T.tangentLength i := by
    have := (T.one_sub_sq_pos i).ne'
    unfold cos2 tangentLength; field_simp
  simp only [dot, bisectorNormal] at h1 h2 ⊢
  linear_combination 2 * T.t i / (1 + T.t i ^ 2) * h1 - cos2 (T.t i) * h2 + (1 - ρ) * h3

/-! ### Chain discs -/

lemma chain_r_pos (i : Fin 3) (j : ℕ) : 0 < T.t i ^ (2 * j) := pow_pos (T.pos i) _

lemma chain_r_le_one (i : Fin 3) (j : ℕ) : T.t i ^ (2 * j) ≤ 1 := pow_le_one₀ (T.pos i).le (T.lt_one i).le

lemma chain_r_succ (i : Fin 3) (j : ℕ) : T.t i ^ (2 * (j + 1)) = T.t i ^ 2 * T.t i ^ (2 * j) := by ring

lemma chain_r_anti (i : Fin 3) {j k : ℕ} (h : j ≤ k) : T.t i ^ (2 * k) ≤ T.t i ^ (2 * j) :=
  pow_le_pow_of_le_one (T.pos i).le (T.lt_one i).le (by omega)

lemma chainDisc_r_pos (i : Fin 3) (j : ℕ) : 0 < (T.chainDisc i j).r := T.chain_r_pos i j

lemma chainDisc_zero (i : Fin 3) : T.chainDisc i 0 = incircle := by
  simp [chainDisc, T.cornerDisc_one i]

lemma chainDisc_inside (i : Fin 3) (j : ℕ) : (T.chainDisc i j).Inside T :=
  T.cornerDisc_inside i (T.chain_r_le_one i j)

/-- Different discs of one chain do not overlap. -/
lemma chainDisc_noOverlap (i : Fin 3) {j k : ℕ} (h : j ≠ k) :
    (T.chainDisc i j).NoOverlap (T.chainDisc i k) := by
  have aux : ∀ {j k : ℕ}, j < k → (T.chainDisc i j).NoOverlap (T.chainDisc i k) := fun {j k} hjk =>
    T.cornerDisc_noOverlap i (T.chain_r_pos i k).le (by
      rw [← T.chain_r_succ]; exact T.chain_r_anti i hjk)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact aux h
  · exact (aux h).symm

/-- Consecutive discs of a chain touch. -/
lemma chainDisc_touch (i : Fin 3) (j : ℕ) :
    ip (ofDisc (T.chainDisc i j)) (ofDisc (T.chainDisc i (j + 1))) = -1 := by
  rw [ip_ofDisc_eq_iff (T.chainDisc_r_pos i j) (T.chainDisc_r_pos i (j + 1))]
  have h := T.cornerDisc_dist_sq_same i (T.t i ^ (2 * j)) (T.t i ^ (2 * (j + 1)))
  have h1 := pow_pos (T.one_sub_sq_pos i) 2
  refine mul_right_cancel₀ h1.ne' ?_
  simp only [chainDisc, cornerDisc_r] at h ⊢
  rw [h, T.chain_r_succ]; ring

/-! ### The gaps between a side and two consecutive chain discs -/

/-- Position along the side (from the touching point of the incircle) of the centre of `dualDisc`. -/
noncomputable def dualPos (i : Fin 3) (j : ℕ) : ℝ :=
  T.tangentLength i * (1 - T.t i ^ (2 * j)) + T.t i * T.t i ^ (2 * j)

/-- The disc whose boundary passes through the three contact points of side `cornerSide i b` and the chain
discs `j` and `j + 1`. Its centre is on the side, its radius is `t · t^(2j)`. -/
noncomputable def dualDisc (i : Fin 3) (b : Bool) (j : ℕ) : Disc where
  x := (T.normal (cornerSide i b)).1 + T.dualPos i j * (T.along i b).1
  y := (T.normal (cornerSide i b)).2 + T.dualPos i j * (T.along i b).2
  r := T.t i * T.t i ^ (2 * j)

/-- The gap between side `cornerSide i b` and the discs `j` and `j + 1` of the chain in corner `i`. -/
noncomputable def rootGap (i : Fin 3) (b : Bool) (j : ℕ) : TriGap where
  v := ![ofSide (T.normal (cornerSide i b)) 1, ofDisc (T.chainDisc i j), ofDisc (T.chainDisc i (j + 1))]
  o := ofDisc (T.dualDisc i b j)

lemma dualDisc_r_pos (i : Fin 3) (b : Bool) (j : ℕ) : 0 < (T.dualDisc i b j).r :=
  mul_pos (T.pos i) (T.chain_r_pos i j)

lemma dualPos_nonneg (i : Fin 3) (j : ℕ) : 0 ≤ T.dualPos i j :=
  add_nonneg (mul_nonneg (T.tangentLength_pos i).le (sub_nonneg.2 (T.chain_r_le_one i j)))
    (mul_pos (T.pos i) (T.chain_r_pos i j)).le

lemma dualPos_le (i : Fin 3) (j : ℕ) : T.dualPos i j ≤ T.tangentLength i := by
  have := mul_le_mul_of_nonneg_right (T.t_le_tangentLength i) (T.chain_r_pos i j).le
  unfold dualPos; linarith

lemma dot_dualDisc (n : ℝ × ℝ) (i : Fin 3) (b : Bool) (j : ℕ) :
    dot n (T.dualDisc i b j).centre
      = dot n (T.normal (cornerSide i b)) + T.dualPos i j * dot n (T.along i b) := by
  simp only [dot, Disc.centre, dualDisc]; ring

/-- An affine bound at the touching point of the incircle and at the corner holds at the centre of
`dualDisc`, which lies between them. The corner is the corner disc of radius `0`. -/
lemma dot_dualDisc_le {n : ℝ × ℝ} {h : ℝ} (i : Fin 3) (b : Bool) (j : ℕ)
    (h1 : dot n (T.normal (cornerSide i b)) ≤ h) (h2 : dot n (T.cornerDisc i 0).centre ≤ h) :
    dot n (T.dualDisc i b j).centre ≤ h := by
  obtain ⟨e1, e2⟩ := T.cornerDisc_frame i b 0
  have h3 : dot n (T.cornerDisc i 0).centre
      = dot n (T.normal (cornerSide i b)) + T.tangentLength i * dot n (T.along i b) := by
    simp only [dot, Disc.centre] at e1 e2 ⊢; rw [e1, e2]; ring
  rw [h3] at h2
  rw [T.dot_dualDisc]
  rcases le_total (dot n (T.along i b)) 0 with hs | hs
  · linarith [mul_nonneg (T.dualPos_nonneg i j) (neg_nonneg.2 hs)]
  · linarith [mul_le_mul_of_nonneg_right (T.dualPos_le i j) hs]

/-- Product of a chain disc and a dual disc in the same corner, from the positions along the side. -/
lemma ip_chainDisc_dualDisc (i : Fin 3) (b : Bool) (m j : ℕ) :
    ip (ofDisc (T.chainDisc i m)) (ofDisc (T.dualDisc i b j))
      = ((T.t i * T.t i ^ (2 * j)) ^ 2
          - (T.tangentLength i * (T.t i ^ (2 * j) - T.t i ^ (2 * m)) - T.t i * T.t i ^ (2 * j)) ^ 2)
        / (2 * T.t i ^ (2 * m) * (T.t i * T.t i ^ (2 * j))) := by
  rw [ip_ofDisc _ _ (T.chainDisc_r_pos i m) (T.dualDisc_r_pos i b j)]
  obtain ⟨e1, e2⟩ := T.cornerDisc_frame i b (T.t i ^ (2 * m))
  have h1 := T.along_self i b
  have h2 := T.normal_along i b
  have h3 := T.dot_normal_self (cornerSide i b)
  simp only [dot] at h1 h2 h3
  congr 1
  simp only [chainDisc, cornerDisc_r, dualDisc]
  rw [e1, e2, dualPos]
  generalize T.t i ^ (2 * m) = ρ
  generalize T.t i ^ (2 * j) = r
  generalize T.tangentLength i = τ
  linear_combination (-(ρ ^ 2)) * h3 - (τ * (r - ρ) - T.t i * r) ^ 2 * h1
    + 2 * ρ * (τ * (r - ρ) - T.t i * r) * h2

/-- The root gaps are gaps between mutually touching nodes. -/
lemma rootGap_valid (i : Fin 3) (b : Bool) (j : ℕ) : (T.rootGap i b j).Valid := by
  have hp := T.chainDisc_r_pos i
  have hside : ∀ k, ip (ofSide (T.normal (cornerSide i b)) 1) (ofDisc (T.chainDisc i k)) = -1 := fun k => by
    rw [ip_ofSide_eq_iff _ _ (hp k)]
    show dot _ (T.cornerDisc i (T.t i ^ (2 * k))).centre + T.t i ^ (2 * k) = 1
    rw [T.normal_dot_cornerDisc]; ring
  have hdual : ∀ k, (k = j ∨ k = j + 1) →
      ip (ofDisc (T.chainDisc i k)) (ofDisc (T.dualDisc i b j)) = 0 := fun k hk => by
    rw [T.ip_chainDisc_dualDisc]
    rcases hk with rfl | rfl
    · ring
    · have h := T.tangentLength_mul i
      rw [T.chain_r_succ]
      rw [show T.tangentLength i * (T.t i ^ (2 * j) - T.t i ^ 2 * T.t i ^ (2 * j))
        = 2 * T.t i * T.t i ^ (2 * j) by linear_combination T.t i ^ (2 * j) * h]
      ring
  have ht := T.chainDisc_touch i j
  refine ⟨fun k => ?_, fun k l hkl => ?_, fun k => ?_, ip_ofDisc_self (T.dualDisc_r_pos i b j),
    fun k => ?_, one_div_pos.2 (T.dualDisc_r_pos i b j)⟩
  · fin_cases k
    · exact (ip_ofSide_ofSide _ _ _ _).trans (T.dot_normal_self _)
    · exact ip_ofDisc_self (hp j)
    · exact ip_ofDisc_self (hp (j + 1))
  · fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | skip
    · exact hside j
    · exact hside (j + 1)
    · exact (ip_comm _ _).trans (hside j)
    · exact ht
    · exact (ip_comm _ _).trans (hside (j + 1))
    · exact (ip_comm _ _).trans ht
  · fin_cases k
    · show ip (ofSide _ 1) (ofDisc (T.dualDisc i b j)) = 0
      rw [ip_ofSide_ofDisc _ _ (T.dualDisc_r_pos i b j), T.dot_dualDisc, T.dot_normal_self,
        T.normal_along]
      simp
    · exact hdual j (Or.inl rfl)
    · exact hdual (j + 1) (Or.inr rfl)
  · fin_cases k
    · exact le_refl (0 : ℝ)
    · exact (one_div_pos.2 (hp j)).le
    · exact (one_div_pos.2 (hp (j + 1))).le

/-- `Outside` for a root gap, from the products with the side, the two chain discs and the dual disc. -/
lemma rootGap_outside {c : ℝ} {u : LVec} (i : Fin 3) (b : Bool) (j : ℕ) {a x y z : ℝ}
    (ha : ip u (ofSide (T.normal (cornerSide i b)) 1) = a) (hx : ip u (ofDisc (T.chainDisc i j)) = x)
    (hy : ip u (ofDisc (T.chainDisc i (j + 1))) = y) (hz : ip u (ofDisc (T.dualDisc i b j)) = z)
    (h1 : a + x ≤ 0) (h2 : a + y ≤ 0) (h3 : x + y ≤ 0) (h4 : z ≤ 0) (h5 : a + x + y + 2 * z ≤ -c) :
    Outside c u (T.rootGap i b j) := by
  refine ⟨fun k l hkl => ?_, by simpa [rootGap, hz] using h4, ?_⟩
  · fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | skip
    all_goals simp [rootGap, ha, hx, hy]; linarith
  · simp only [child, ip_add_right, rootGap, Matrix.cons_val, ha, hx, hy, hz]
    linarith

/-! ### Everything below a root gap lies in the triangle, and outside the chain -/

lemma dot_normal_le_one (k l : Fin 3) : dot (T.normal k) (T.normal l) ≤ 1 := by
  have h1 := T.dot_normal_self k
  have h2 := T.dot_normal_self l
  simp only [dot] at h1 h2 ⊢
  nlinarith [sq_nonneg ((T.normal k).1 - (T.normal l).1), sq_nonneg ((T.normal k).2 - (T.normal l).2)]

lemma rootGap_outside_side (i : Fin 3) (b : Bool) (j : ℕ) (k : Fin 3) :
    Outside 1 (ofSide (T.normal k) 1) (T.rootGap i b j) := by
  have ha := T.dot_normal_le_one k (cornerSide i b)
  have hx := (ip_ofSide_le_iff _ _ (T.chainDisc_r_pos i j)).2 (T.chainDisc_inside i j k)
  have hy := (ip_ofSide_le_iff _ _ (T.chainDisc_r_pos i (j + 1))).2 (T.chainDisc_inside i (j + 1) k)
  have hz : ip (ofSide (T.normal k) 1) (ofDisc (T.dualDisc i b j)) ≤ 0 := by
    rw [ip_ofSide_ofDisc _ _ (T.dualDisc_r_pos i b j)]
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (T.dualDisc_r_pos i b j).le
    exact T.dot_dualDisc_le i b j ha (by simpa using T.cornerDisc_inside i zero_le_one k)
  exact T.rootGap_outside i b j (ip_ofSide_ofSide _ _ _ _) rfl rfl rfl (by linarith) (by linarith)
    (by linarith) hz (by linarith)

lemma rootGap_outside_chain (i : Fin 3) (b : Bool) (j m : ℕ) :
    Outside 1 (ofDisc (T.chainDisc i m)) (T.rootGap i b j) := by
  have ha : ip (ofDisc (T.chainDisc i m)) (ofSide (T.normal (cornerSide i b)) 1) = -1 := by
    rw [ip_comm, ip_ofSide_eq_iff _ _ (T.chainDisc_r_pos i m)]
    show dot _ (T.cornerDisc i (T.t i ^ (2 * m))).centre + T.t i ^ (2 * m) = 1
    rw [T.normal_dot_cornerDisc]; ring
  have hself : ∀ k, ip (ofDisc (T.chainDisc i k)) (ofDisc (T.chainDisc i k)) = 1 := fun k =>
    ip_ofDisc_self (T.chainDisc_r_pos i k)
  have hne : ∀ k, m ≠ k → ip (ofDisc (T.chainDisc i m)) (ofDisc (T.chainDisc i k)) ≤ -1 := fun k hk =>
    (ip_ofDisc_le_iff (T.chainDisc_r_pos i m) (T.chainDisc_r_pos i k)).2 (T.chainDisc_noOverlap i hk)
  -- the touching point of disc `m` is not strictly inside the dual disc
  have hz : ip (ofDisc (T.chainDisc i m)) (ofDisc (T.dualDisc i b j)) ≤ 0 := by
    rw [T.ip_chainDisc_dualDisc]
    have hr := T.chain_r_pos i j
    have hρ := T.chain_r_pos i m
    have ht := T.pos i
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have hτ := T.tangentLength_pos i
    have hτ2 := T.tangentLength_mul i
    have htr := mul_pos ht hr
    rcases Nat.lt_or_ge j m with h | h
    · have h1 := T.chain_r_anti i (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, T.chain_r_succ] at h1
      have h2 : 2 * (T.t i * T.t i ^ (2 * j))
          ≤ T.tangentLength i * (T.t i ^ (2 * j) - T.t i ^ (2 * m)) := by
        have := mul_le_mul_of_nonneg_left h1 hτ.le
        linear_combination this - T.t i ^ (2 * j) * hτ2
      nlinarith
    · have h1 := mul_nonneg hτ.le (sub_nonneg.2 (T.chain_r_anti i h))
      nlinarith
  have hxy : ip (ofDisc (T.chainDisc i m)) (ofDisc (T.chainDisc i j)) ≤ 1 ∧
      ip (ofDisc (T.chainDisc i m)) (ofDisc (T.chainDisc i (j + 1))) ≤ 1 ∧
      ip (ofDisc (T.chainDisc i m)) (ofDisc (T.chainDisc i j))
        + ip (ofDisc (T.chainDisc i m)) (ofDisc (T.chainDisc i (j + 1))) ≤ 0 := by
    by_cases h1 : m = j
    · subst h1
      have := hne (m + 1) (by omega)
      rw [hself]; exact ⟨le_rfl, by linarith, by linarith⟩
    · by_cases h2 : m = j + 1
      · subst h2
        have := hne j h1
        rw [hself]; exact ⟨by linarith, le_rfl, by linarith⟩
      · have := hne j h1
        have := hne (j + 1) h2
        exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hx, hy, hxy⟩ := hxy
  exact T.rootGap_outside i b j ha rfl rfl rfl (by linarith) (by linarith) hxy hz (by linarith)

/-! ### Separating lines -/

/-- `D` lies in the sector of corner `i`: between the two rays from the incentre through the touching
points of the incircle on the sides at corner `i`. -/
def InSector (i : Fin 3) (D : Disc) : Prop := ∀ b, D.r ≤ dot (T.along i b) D.centre

variable {T} in
/-- Discs in the sectors of different corners do not overlap. -/
lemma InSector.noOverlap {i k : Fin 3} (hik : i ≠ k) {D E : Disc} (hD : T.InSector i D)
    (hE : T.InSector k E) (hDr : 0 ≤ D.r) (hEr : 0 ≤ E.r) : D.NoOverlap E := by
  -- corners `i` and `i + 1` have side `i + 2` in common
  have aux : ∀ {i : Fin 3} {D E : Disc}, T.InSector i D → T.InSector (i + 1) E → 0 ≤ D.r → 0 ≤ E.r →
      D.NoOverlap E := fun {i D E} hD hE hDr hEr => by
    refine Disc.noOverlap_of_separated (T.along i true) (T.along_self i true) 0 ?_ ?_ hDr hEr
    · simpa using hD true
    · have := hE false
      simp only [along, fin3_add_one_add_one, dot] at this ⊢
      linarith
  rcases fin3_ne_cases hik with rfl | rfl
  · exact aux hD hE hDr hEr
  · exact (aux hE hD hEr hDr).symm

lemma le_tangentLength_mul (i : Fin 3) (j : ℕ) :
    T.t i ^ (2 * (j + 1)) ≤ T.tangentLength i * (1 - T.t i ^ (2 * (j + 1))) := by
  have h1 := T.chain_r_le_sq i j
  have h2 := T.tangentLength_mul i
  have h3 := T.pos i
  have h4 := T.lt_one i
  have h5 := mul_le_mul_of_nonneg_left h1 (T.tangentLength_pos i).le
  nlinarith

lemma chainDisc_inSector (i : Fin 3) (j : ℕ) : T.InSector i (T.chainDisc i (j + 1)) := fun b => by
  show T.t i ^ (2 * (j + 1)) ≤ dot (T.along i b) (T.cornerDisc i (T.t i ^ (2 * (j + 1)))).centre
  rw [T.along_dot_cornerDisc]; exact T.le_tangentLength_mul i j

lemma along_dot_normal_nonneg (i : Fin 3) (b c : Bool) :
    0 ≤ dot (T.along i c) (T.normal (cornerSide i b)) := by
  by_cases h : c = b
  · subst h; rw [dot_comm, T.normal_along]
  · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
    obtain ⟨e1, e2⟩ := T.along_other i b
    have h1 := T.normal_along i b
    have h2 := T.dot_normal_self (cornerSide i b)
    have h3 := sin4_pos (T.pos i) (T.lt_one i)
    simp only [dot] at h1 h2 ⊢
    rw [e1, e2]
    have : sin4 (T.t i)
        = (sin4 (T.t i) * (T.normal (cornerSide i b)).1 - cos4 (T.t i) * (T.along i b).1)
          * (T.normal (cornerSide i b)).1
        + (sin4 (T.t i) * (T.normal (cornerSide i b)).2 - cos4 (T.t i) * (T.along i b).2)
          * (T.normal (cornerSide i b)).2 := by
      linear_combination cos4 (T.t i) * h1 - sin4 (T.t i) * h2
    linarith

lemma dot_neg_left (p q : ℝ × ℝ) : dot (-p) q = -dot p q := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring

lemma rootGap_outside_sector (i : Fin 3) (b : Bool) (j : ℕ) (c : Bool) :
    Outside 1 (ofSide (-T.along i c) 0) (T.rootGap i b j) := by
  have ha : dot (-T.along i c) (T.normal (cornerSide i b)) ≤ 0 := by
    rw [dot_neg_left]; linarith [T.along_dot_normal_nonneg i b c]
  have hchain : ∀ k, ip (ofSide (-T.along i c) 0) (ofDisc (T.chainDisc i k))
      = -(T.tangentLength i * (1 - T.t i ^ (2 * k))) / T.t i ^ (2 * k) := fun k => by
    rw [ip_ofSide_ofDisc _ _ (T.chainDisc_r_pos i k), dot_neg_left]
    simp only [chainDisc, cornerDisc_r, T.along_dot_cornerDisc, sub_zero]
  have hx : ip (ofSide (-T.along i c) 0) (ofDisc (T.chainDisc i j)) ≤ 0 := by
    rw [hchain]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg (T.tangentLength_pos i).le
      (sub_nonneg.2 (T.chain_r_le_one i j)))) (T.chain_r_pos i j).le
  have hy : ip (ofSide (-T.along i c) 0) (ofDisc (T.chainDisc i (j + 1))) ≤ -1 := by
    rw [hchain, div_le_iff₀ (T.chain_r_pos i (j + 1))]
    linarith [T.le_tangentLength_mul i j]
  have hz : ip (ofSide (-T.along i c) 0) (ofDisc (T.dualDisc i b j)) ≤ 0 := by
    rw [ip_ofSide_ofDisc _ _ (T.dualDisc_r_pos i b j)]
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (T.dualDisc_r_pos i b j).le
    refine T.dot_dualDisc_le i b j ha ?_
    rw [dot_neg_left, T.along_dot_cornerDisc]
    linarith [T.tangentLength_pos i]
  exact T.rootGap_outside i b j (ip_ofSide_ofSide _ _ _ _) rfl rfl rfl (by linarith) (by linarith)
    (by linarith) hz (by linarith)

/-- The gaps along one side of a corner lie on one side of the bisector. -/
lemma rootGap_outside_bisector (i : Fin 3) (b : Bool) (j : ℕ) :
    Outside 1 (ofSide (-T.bisectorNormal i b) 0) (T.rootGap i b j) := by
  have hs : 0 < 2 * T.t i / (1 + T.t i ^ 2) := by have := T.pos i; positivity
  have h1 := T.along_self i b
  have h2 := T.normal_along i b
  have h3 := T.dot_normal_self (cornerSide i b)
  have ha : dot (-T.bisectorNormal i b) (T.normal (cornerSide i b)) = -(2 * T.t i / (1 + T.t i ^ 2)) := by
    rw [dot_neg_left]
    simp only [dot, bisectorNormal] at h1 h2 h3 ⊢
    linear_combination (-(2 * T.t i / (1 + T.t i ^ 2))) * h3 + cos2 (T.t i) * h2
  have ha' : dot (-T.bisectorNormal i b) (T.along i b) = cos2 (T.t i) := by
    rw [dot_neg_left]
    simp only [dot, bisectorNormal] at h1 h2 h3 ⊢
    linear_combination (-(2 * T.t i / (1 + T.t i ^ 2))) * h2 + cos2 (T.t i) * h1
  have hchain : ∀ k, ip (ofSide (-T.bisectorNormal i b) 0) (ofDisc (T.chainDisc i k)) = 0 := fun k => by
    rw [ip_ofSide_ofDisc _ _ (T.chainDisc_r_pos i k), dot_neg_left, chainDisc,
      T.bisectorNormal_dot_cornerDisc]
    simp
  have hz : ip (ofSide (-T.bisectorNormal i b) 0) (ofDisc (T.dualDisc i b j)) = -1 := by
    rw [ip_ofSide_ofDisc _ _ (T.dualDisc_r_pos i b j), T.dot_dualDisc, ha, ha',
      div_eq_iff (T.dualDisc_r_pos i b j).ne']
    have := (T.one_sub_sq_pos i).ne'
    simp only [dualDisc, dualPos, cos2, tangentLength]
    field_simp
    ring
  exact T.rootGap_outside i b j ((ip_ofSide_ofSide _ _ _ _).trans ha) (hchain j) (hchain (j + 1)) hz
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The perpendicular to the side at the touching point of chain disc `j + 1` has the root gap `j` on
one side … -/
lemma rootGap_outside_before (i : Fin 3) (b : Bool) (j : ℕ) :
    Outside 1 (ofSide (T.along i b) (T.tangentLength i * (1 - T.t i ^ (2 * (j + 1)))))
      (T.rootGap i b j) := by
  have hτ := T.tangentLength_pos i
  have hτ2 := T.tangentLength_mul i
  have hr := T.chain_r_pos i j
  have ht := T.pos i
  have ha : dot (T.along i b) (T.normal (cornerSide i b)) = 0 := by rw [dot_comm, T.normal_along]
  have hx : ip (ofSide (T.along i b) (T.tangentLength i * (1 - T.t i ^ (2 * (j + 1)))))
      (ofDisc (T.chainDisc i j)) ≤ 0 := by
    rw [ip_ofSide_ofDisc _ _ (T.chainDisc_r_pos i j), chainDisc, T.along_dot_cornerDisc]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hr.le
    linarith [mul_le_mul_of_nonneg_left (T.chain_r_anti i (Nat.le_add_right j 1)) hτ.le]
  have hy : ip (ofSide (T.along i b) (T.tangentLength i * (1 - T.t i ^ (2 * (j + 1)))))
      (ofDisc (T.chainDisc i (j + 1))) = 0 := by
    rw [ip_ofSide_ofDisc _ _ (T.chainDisc_r_pos i (j + 1)), chainDisc, T.along_dot_cornerDisc]
    simp
  have hz : ip (ofSide (T.along i b) (T.tangentLength i * (1 - T.t i ^ (2 * (j + 1)))))
      (ofDisc (T.dualDisc i b j)) = -1 := by
    rw [ip_ofSide_ofDisc _ _ (T.dualDisc_r_pos i b j), T.dot_dualDisc, ha, T.along_self,
      div_eq_iff (T.dualDisc_r_pos i b j).ne', T.chain_r_succ]
    simp only [dualDisc, dualPos]
    linear_combination (-(T.t i ^ (2 * j))) * hτ2
  exact T.rootGap_outside i b j ((ip_ofSide_ofSide _ _ _ _).trans ha) rfl hy hz
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- … and all later root gaps on the other side. -/
lemma rootGap_outside_after (i : Fin 3) (b : Bool) {j k : ℕ} (hjk : j < k) :
    Outside 1 (ofSide (-T.along i b) (-(T.tangentLength i * (1 - T.t i ^ (2 * (j + 1))))))
      (T.rootGap i b k) := by
  have hτ := T.tangentLength_pos i
  have ha : dot (-T.along i b) (T.normal (cornerSide i b)) = 0 := by
    rw [dot_neg_left, dot_comm, T.normal_along, neg_zero]
  have hchain : ∀ l, j + 1 ≤ l →
      ip (ofSide (-T.along i b) (-(T.tangentLength i * (1 - T.t i ^ (2 * (j + 1))))))
        (ofDisc (T.chainDisc i l)) ≤ 0 := fun l hl => by
    rw [ip_ofSide_ofDisc _ _ (T.chainDisc_r_pos i l), chainDisc, dot_neg_left, T.along_dot_cornerDisc]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (T.chain_r_pos i l).le
    linarith [mul_le_mul_of_nonneg_left (T.chain_r_anti i hl) hτ.le]
  have hz : ip (ofSide (-T.along i b) (-(T.tangentLength i * (1 - T.t i ^ (2 * (j + 1))))))
      (ofDisc (T.dualDisc i b k)) ≤ -1 := by
    rw [ip_ofSide_ofDisc _ _ (T.dualDisc_r_pos i b k), dot_neg_left, T.dot_dualDisc, dot_comm,
      T.normal_along, T.along_self, div_le_iff₀ (T.dualDisc_r_pos i b k)]
    simp only [dualDisc, dualPos]
    linarith [mul_le_mul_of_nonneg_left (T.chain_r_anti i (show j + 1 ≤ k from hjk)) hτ.le]
  have hx := hchain k hjk
  have hy := hchain (k + 1) (by omega)
  exact T.rootGap_outside i b k ((ip_ofSide_ofSide _ _ _ _).trans ha) rfl rfl rfl
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

end Triangle

/-! ### Labels and discs of the gasket -/

/-- Labels for the discs of the gasket of a triangle. -/
inductive GasketLabel
  /-- The incircle. -/
  | incircle
  /-- Disc `j + 1` of the chain in corner `i`. -/
  | chain (i : Fin 3) (j : ℕ)
  /-- The disc inscribed in the gap reached by the steps `p` from the gap between side `cornerSide i b`
  and the chain discs `j` and `j + 1` of corner `i`. -/
  | gap (i : Fin 3) (b : Bool) (j : ℕ) (p : List (Fin 3))
  deriving DecidableEq

namespace GasketLabel

variable (T : Triangle)

/-- The disc with a given label. -/
noncomputable def disc : GasketLabel → Disc
  | incircle => Triangle.incircle
  | chain i j => T.chainDisc i (j + 1)
  | gap i b j p => toDisc ((T.rootGap i b j).below p).child

/-- The vector of the disc in a gap is the child vector of the gap. -/
lemma ofDisc_gap (i : Fin 3) (b : Bool) (j : ℕ) (p : List (Fin 3)) :
    ofDisc (disc T (gap i b j p)) = ((T.rootGap i b j).below p).child :=
  have h := (T.rootGap_valid i b j).below p
  ofDisc_toDisc h.child_self h.child_curv_pos

lemma disc_r_pos (a : GasketLabel) : 0 < (disc T a).r := by
  cases a with
  | incircle => exact zero_lt_one
  | chain i j => exact T.chainDisc_r_pos i (j + 1)
  | gap i b j p => exact toDisc_r_pos ((T.rootGap_valid i b j).below p).child_curv_pos

/-- If a root gap lies in the half-plane `⟪n, p⟫ ≤ h`, in the sense of `Outside`, then so does every disc
below it. -/
lemma gap_halfPlane {n : ℝ × ℝ} {h : ℝ} {i : Fin 3} {b : Bool} {j : ℕ}
    (ho : Outside 1 (ofSide n h) (T.rootGap i b j)) (p : List (Fin 3)) :
    dot n (disc T (gap i b j p)).centre + (disc T (gap i b j p)).r ≤ h := by
  rw [← ip_ofSide_le_iff n h (disc_r_pos T _), ofDisc_gap]
  exact ho.below p

lemma disc_inside (a : GasketLabel) : (disc T a).Inside T := by
  cases a with
  | incircle => show Triangle.incircle.Inside T; rw [← T.chainDisc_zero 0]; exact T.chainDisc_inside 0 0
  | chain i j => exact T.chainDisc_inside i (j + 1)
  | gap i b j p => exact fun k => gap_halfPlane T (T.rootGap_outside_side i b j k) p

lemma gap_inSector (i : Fin 3) (b : Bool) (j : ℕ) (p : List (Fin 3)) :
    T.InSector i (disc T (gap i b j p)) := fun c => by
  have := gap_halfPlane T (T.rootGap_outside_sector i b j c) p
  rw [dot_neg_left] at this
  linarith

/-- Discs in the gaps of a corner do not overlap the chain of that corner (including the incircle). -/
lemma chain_noOverlap_gap (i : Fin 3) (m : ℕ) (b : Bool) (j : ℕ) (p : List (Fin 3)) :
    (T.chainDisc i m).NoOverlap (disc T (gap i b j p)) := by
  rw [← ip_ofDisc_le_iff (T.chainDisc_r_pos i m) (disc_r_pos T _), ofDisc_gap]
  exact (T.rootGap_outside_chain i b j m).below p

/-- Different gap discs do not overlap. -/
lemma gap_noOverlap_gap {i k : Fin 3} {b c : Bool} {j l : ℕ} {p q : List (Fin 3)}
    (h : gap i b j p ≠ gap k c l q) : (disc T (gap i b j p)).NoOverlap (disc T (gap k c l q)) := by
  have hr := fun a => (disc_r_pos T a).le
  by_cases hik : i = k
  swap
  · exact (gap_inSector T i b j p).noOverlap hik (gap_inSector T k c l q) (hr _) (hr _)
  subst hik
  by_cases hbc : b = c
  swap
  · -- the bisector separates the two sides of the corner
    obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
    have h1 := gap_halfPlane T (T.rootGap_outside_bisector i b j) p
    have h2 := gap_halfPlane T (T.rootGap_outside_bisector i (!b) l) q
    rw [dot_neg_left] at h1
    rw [T.bisectorNormal_not, neg_neg] at h2
    exact Disc.noOverlap_of_separated _ (T.bisectorNormal_self i b) 0 (by linarith) (by linarith)
      (hr _) (hr _)
  subst hbc
  -- the perpendicular to the side separates different `j`
  have aux : ∀ {j l : ℕ} (p q : List (Fin 3)), j < l →
      (disc T (gap i b l q)).NoOverlap (disc T (gap i b j p)) := fun {j l} p q hjl => by
    have h1 := gap_halfPlane T (T.rootGap_outside_before i b j) p
    have h2 := gap_halfPlane T (T.rootGap_outside_after i b hjl) q
    rw [dot_neg_left] at h2
    exact Disc.noOverlap_of_separated _ (T.along_self i b)
      (T.tangentLength i * (1 - T.t i ^ (2 * (j + 1)))) (by linarith) (by linarith) (hr _) (hr _)
  rcases Nat.lt_trichotomy j l with hjl | rfl | hjl
  · exact (aux p q hjl).symm
  · rw [← ip_ofDisc_le_iff (disc_r_pos T _) (disc_r_pos T _), ofDisc_gap, ofDisc_gap]
    exact (T.rootGap_valid i b j).below_ne fun hpq => h (by rw [hpq])
  · exact aux q p hjl

/-- **Discs with different labels do not overlap.** -/
theorem disc_noOverlap {a b : GasketLabel} (h : a ≠ b) : (disc T a).NoOverlap (disc T b) := by
  have hr := fun a => (disc_r_pos T a).le
  have h1 : ∀ i j, (disc T incircle).NoOverlap (disc T (chain i j)) := fun i j => by
    show Triangle.incircle.NoOverlap _
    rw [← T.chainDisc_zero i]; exact T.chainDisc_noOverlap i (by omega)
  have h2 : ∀ i b j p, (disc T incircle).NoOverlap (disc T (gap i b j p)) := fun i b j p => by
    show Triangle.incircle.NoOverlap _
    rw [← T.chainDisc_zero i]; exact chain_noOverlap_gap T i 0 b j p
  have h3 : ∀ i m k b j p, (disc T (chain i m)).NoOverlap (disc T (gap k b j p)) := fun i m k b j p => by
    by_cases hik : i = k
    · subst hik; exact chain_noOverlap_gap T i (m + 1) b j p
    · exact (T.chainDisc_inSector i m).noOverlap hik (gap_inSector T k b j p) (hr (chain i m)) (hr _)
  match a, b with
  | incircle, incircle => exact absurd rfl h
  | incircle, chain i j => exact h1 i j
  | incircle, gap i b j p => exact h2 i b j p
  | chain i j, incircle => exact (h1 i j).symm
  | chain i j, chain k l =>
    by_cases hik : i = k
    · subst hik; exact T.chainDisc_noOverlap i fun hjl => h (by rw [Nat.succ_injective hjl])
    · exact (T.chainDisc_inSector i j).noOverlap hik (T.chainDisc_inSector k l) (hr (chain i j))
        (hr (chain k l))
  | chain i m, gap k b j p => exact h3 i m k b j p
  | gap i b j p, incircle => exact (h2 i b j p).symm
  | gap k b j p, chain i m => exact (h3 i m k b j p).symm
  | gap .., gap .. => exact gap_noOverlap_gap T h

end GasketLabel

/-- A disc of positive radius overlaps itself. -/
lemma Disc.not_noOverlap_self {D : Disc} (hD : 0 < D.r) : ¬ D.NoOverlap D := by
  unfold Disc.NoOverlap; nlinarith

/-- **The Apollonian gasket of the triangle `T`**: all discs obtained from the three sides by putting the
inscribed disc into every gap between three mutually touching nodes, again and again. -/
def Gasket (T : Triangle) : Set Disc := Set.range (GasketLabel.disc T)

namespace Gasket

variable {T : Triangle} {D E : Disc}

lemma r_pos (hD : D ∈ Gasket T) : 0 < D.r := by
  obtain ⟨a, rfl⟩ := hD; exact GasketLabel.disc_r_pos T a

lemma inside (hD : D ∈ Gasket T) : D.Inside T := by
  obtain ⟨a, rfl⟩ := hD; exact GasketLabel.disc_inside T a

/-- **Two discs of the gasket are equal or do not overlap.** -/
theorem eq_or_noOverlap (hD : D ∈ Gasket T) (hE : E ∈ Gasket T) : D = E ∨ D.NoOverlap E := by
  obtain ⟨a, rfl⟩ := hD
  obtain ⟨b, rfl⟩ := hE
  by_cases h : a = b
  · exact Or.inl (by rw [h])
  · exact Or.inr (GasketLabel.disc_noOverlap T h)

end Gasket

/-- Different labels have different discs. -/
lemma GasketLabel.disc_injective (T : Triangle) : Function.Injective (GasketLabel.disc T) := by
  intro a b h
  by_contra hab
  have := GasketLabel.disc_noOverlap T hab
  rw [h] at this
  exact Disc.not_noOverlap_self (GasketLabel.disc_r_pos T b) this

/-- Discs of the gasket with different labels form a packing. -/
noncomputable def GasketLabel.packing (T : Triangle) {n : ℕ} (f : Fin n → GasketLabel)
    (hf : Function.Injective f) : Packing T n where
  disc k := GasketLabel.disc T (f k)
  radius_nonneg k := (GasketLabel.disc_r_pos T (f k)).le
  inside k := GasketLabel.disc_inside T (f k)
  noOverlap _ _ hkl := GasketLabel.disc_noOverlap T (hf.ne hkl)

/-! ### Explicit members -/

/-- Labels for the discs of the gasket with a simple radius: the incircle, the chain discs, and the first
disc in each gap between a side and two consecutive chain discs. -/
inductive ExplicitLabel
  /-- The incircle, radius `1`. -/
  | incircle
  /-- Disc `j + 1` of the chain in corner `i`, radius `t ^ (2 (j + 1))`. -/
  | chain (i : Fin 3) (j : ℕ)
  /-- The disc between chain discs `j`, `j + 1` of corner `i` and side `cornerSide i b`, radius
  `(t ^ (j + 1) / (1 + t))²`. -/
  | side (i : Fin 3) (b : Bool) (j : ℕ)
  deriving DecidableEq

namespace ExplicitLabel

/-- The radius of the disc with a given label. -/
noncomputable def radius (T : Triangle) : ExplicitLabel → ℝ
  | incircle => 1
  | chain i j => T.t i ^ (2 * (j + 1))
  | side i _ j => (T.t i ^ (j + 1) / (1 + T.t i)) ^ 2

/-- The label in the full gasket. -/
def toGasket : ExplicitLabel → GasketLabel
  | incircle => .incircle
  | chain i j => .chain i j
  | side i b j => .gap i b j []

lemma toGasket_injective : Function.Injective toGasket := by
  rintro (_ | ⟨i, j⟩ | ⟨i, b, j⟩) (_ | ⟨k, l⟩ | ⟨k, c, l⟩) h <;> simp_all [toGasket]

/-- The disc with a given label. -/
noncomputable def disc (T : Triangle) (a : ExplicitLabel) : Disc := GasketLabel.disc T a.toGasket

lemma disc_mem (T : Triangle) (a : ExplicitLabel) : a.disc T ∈ Gasket T := ⟨a.toGasket, rfl⟩

/-- The curvature of a side disc is `1/r + 1/r' + 2/(t r) = ((1 + t) / t^(j+1))²`, with `r = t^(2j)` and
`r' = t² r`. -/
lemma disc_r (T : Triangle) (a : ExplicitLabel) : (a.disc T).r = a.radius T := by
  cases a with
  | incircle => rfl
  | chain i j => rfl
  | side i b j =>
    have ht := T.pos i
    show 1 / ((T.rootGap i b j).child 2) = (T.t i ^ (j + 1) / (1 + T.t i)) ^ 2
    have : (T.rootGap i b j).child 2
        = 0 + 1 / T.t i ^ (2 * j) + 1 / T.t i ^ (2 * (j + 1)) + 1 / (T.t i * T.t i ^ (2 * j))
          + 1 / (T.t i * T.t i ^ (2 * j)) := rfl
    rw [this, T.chain_r_succ, pow_mul' (T.t i) 2 j, pow_succ]
    have hp := pow_pos ht j
    field_simp
    ring

/-- **Any discs with different explicit labels can be packed together.** -/
theorem exists_packing (T : Triangle) {n : ℕ} (f : Fin n → ExplicitLabel) (hf : Function.Injective f) :
    ∃ P : Packing T n, ∀ k, P.disc k = (f k).disc T ∧ (P.disc k).r = (f k).radius T :=
  ⟨GasketLabel.packing T (fun k => (f k).toGasket) (toGasket_injective.comp hf),
    fun k => ⟨rfl, (f k).disc_r T⟩⟩

/-- The same for a list of `n` labels without repetitions, with the area. -/
theorem exists_packing_of_nodup (T : Triangle) {n : ℕ} (l : List ExplicitLabel) (hl : l.Nodup)
    (hn : l.length = n) :
    ∃ P : Packing T n, (∀ k, (P.disc k).r = (l.get (k.cast hn.symm)).radius T) ∧
      P.area = (l.map fun a => a.radius T ^ 2).sum := by
  subst hn
  obtain ⟨P, hP⟩ := exists_packing T l.get (List.nodup_iff_injective_get.1 hl)
  refine ⟨P, fun k => (hP k).2, ?_⟩
  unfold Packing.area
  simp only [(hP _).2]
  exact Fin.sum_univ_fun_getElem l fun a => a.radius T ^ 2

end ExplicitLabel

end Malfatti
