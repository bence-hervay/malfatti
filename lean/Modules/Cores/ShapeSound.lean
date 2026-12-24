import Modules.Cores.Mean
import Checker.Check

/-!
# The integer checks for discs mean what they should

`reach_sound`: a disc that passes the check `reach` reaches the outer node. `grow_sound`: if three discs reach a node at the corners of a cell, their mean reaches it for the shapes in between, if the radius is larger by the
bump of `grow`. Here everything is in the coordinates of `Check`.
-/

namespace Malfatti

namespace Cores

/-- The real numbers behind the integers. -/
noncomputable def IDisc.X (d : IDisc) : ℝ := d.x / 2 ^ 20 - 64
noncomputable def IDisc.Y (d : IDisc) : ℝ := d.y / 2 ^ 20 - 4
noncomputable def IDisc.R (d : IDisc) : ℝ := d.r / 2 ^ 20
noncomputable def Param.P (a : Param) : ℝ := a.p / 2 ^ 16
noncomputable def Param.Q (a : Param) : ℝ := a.q / 2 ^ 16

lemma IDisc.R_nonneg (d : IDisc) : 0 ≤ d.R := by unfold IDisc.R; positivity
lemma Param.P_nonneg (a : Param) : 0 ≤ a.P := by unfold Param.P; positivity
lemma Param.Q_nonneg (a : Param) : 0 ≤ a.Q := by unfold Param.Q; positivity

/-- The disc with centre `(x, y)` and radius `r` reaches the outer node for the shape `(p, q)`. -/
def Reach (K : Kind) (p q : ℝ) (node : ℕ) (x y r : ℝ) : Prop :=
  match K, node with
  | .triangle, 0 => y ≤ r
  | .corner, 0 => p ^ 2 * (x ^ 2 + y ^ 2 - r ^ 2) + 2 * (y - r) ≤ 0
  | .gap, 0 => p * (x ^ 2 + y ^ 2 - r ^ 2) + 2 * (y - r) ≤ 0
  | .gap, 1 => x ^ 2 + (y - 1) ^ 2 ≤ (r + 1) ^ 2
  | _, 1 => q ^ 2 * (y - r) - 2 * q * x - (r + y - 2) ≤ 0
  | .gap, _ => (q ^ 2 - p) * (x ^ 2 + y ^ 2 - r ^ 2) + 2 * p * (y - r) + 4 * q * x - 2 * (r + y - 2) ≤ 0
  | _, _ => p ^ 2 * (y - r) + 2 * p * x - (r + y - 2) ≤ 0

namespace Check

/-! ### One shape -/

lemma dist_sq (a b : ℕ) : ((dist a b * dist a b : ℕ) : ℝ) = ((a : ℝ) - b) ^ 2 := by
  rcases Nat.le_total a b with h | h
  · simp only [dist, Nat.sub_eq_zero_of_le h, Nat.zero_add]
    push_cast [Nat.cast_sub h]; ring
  · simp only [dist, Nat.sub_eq_zero_of_le h, Nat.add_zero]
    push_cast [Nat.cast_sub h]; ring

lemma cast_le {a b : ℕ} (h : Nat.ble a b = true) : (a : ℝ) ≤ b := by exact_mod_cast Nat.le_of_ble_eq_true h

/-- Two discs that pass the check overlap or touch. -/
lemma overlap_sound {d e : IDisc} (h : overlap d e = true) : (d.X - e.X) ^ 2 + (d.Y - e.Y) ^ 2 ≤ (d.R + e.R) ^ 2 := by
  have h1 := cast_le h
  rw [Nat.cast_add, dist_sq, dist_sq] at h1
  push_cast at h1
  simp only [IDisc.X, IDisc.Y, IDisc.R]
  have e1 : ((d.x : ℝ) / 2 ^ 20 - 64 - (e.x / 2 ^ 20 - 64)) ^ 2 + ((d.y : ℝ) / 2 ^ 20 - 4 - (e.y / 2 ^ 20 - 4)) ^ 2
      = (((d.x : ℝ) - e.x) ^ 2 + ((d.y : ℝ) - e.y) ^ 2) / 2 ^ 40 := by ring
  have e2 : ((d.r : ℝ) / 2 ^ 20 + e.r / 2 ^ 20) ^ 2 = ((d.r + e.r) * (d.r + e.r)) / 2 ^ 40 := by ring
  rw [e1, e2]
  gcongr

lemma norm_cast' (d : IDisc) : (norm d : ℝ) = (d.X ^ 2 + d.Y ^ 2) * 2 ^ 40 := by
  have h : (norm d : ℝ) = ((d.x : ℝ) - (0x4000000 : ℕ)) ^ 2 + ((d.y : ℝ) - (0x400000 : ℕ)) ^ 2 := by
    rw [← dist_sq, ← dist_sq, ← Nat.cast_add, norm]
  rw [h]; simp only [IDisc.X, IDisc.Y]; push_cast; ring

lemma r_cast (d : IDisc) : (d.r : ℝ) = d.R * 2 ^ 20 := by unfold IDisc.R; ring
lemma x_cast (d : IDisc) : (d.x : ℝ) = (d.X + 64) * 2 ^ 20 := by unfold IDisc.X; ring
lemma y_cast (d : IDisc) : (d.y : ℝ) = (d.Y + 4) * 2 ^ 20 := by unfold IDisc.Y; ring
lemma p_cast (a : Param) : (a.p : ℝ) = a.P * 2 ^ 16 := by unfold Param.P; ring
lemma q_cast (a : Param) : (a.q : ℝ) = a.Q * 2 ^ 16 := by unfold Param.Q; ring

lemma reachRight_sound {a : Param} {d : IDisc} (h : reachRight a.q d = true) : a.Q ^ 2 * (d.Y - d.R) - 2 * a.Q * d.X - (d.R + d.Y - 2) ≤ 0 := by
  have h1 := cast_le h
  push_cast [c32, c43, c53, c53t, c75] at h1
  rw [r_cast, x_cast, y_cast, q_cast] at h1
  linarith

lemma reachLeft_sound {a : Param} {d : IDisc} (h : reachLeft a.p d = true) : a.P ^ 2 * (d.Y - d.R) + 2 * a.P * d.X - (d.R + d.Y - 2) ≤ 0 := by
  have h1 := cast_le h
  push_cast [c32, c43, c53, c53t, c75] at h1
  rw [r_cast, x_cast, y_cast, p_cast] at h1
  linarith

lemma reachBottom_sound {κ : ℕ} {d : IDisc} (h : reachBottom κ d = true) : (κ : ℝ) / 2 ^ 32 * (d.X ^ 2 + d.Y ^ 2 - d.R ^ 2) + 2 * (d.Y - d.R) ≤ 0 := by
  have h1 := cast_le h
  push_cast [c32, c43, c53, c53t, c75] at h1
  rw [norm_cast', r_cast, y_cast] at h1
  linarith

lemma reachThird_sound {a : Param} {d : IDisc} (h : reachThird a.p a.q d = true) :
    (a.Q ^ 2 - a.P) * (d.X ^ 2 + d.Y ^ 2 - d.R ^ 2) + 2 * a.P * (d.Y - d.R) + 4 * a.Q * d.X - 2 * (d.R + d.Y - 2) ≤ 0 := by
  have h1 := of_decide_eq_true h
  have h2 := (Int.cast_le (R := ℝ)).2 h1
  push_cast [c37, c38, c53, c74t] at h2
  rw [norm_cast', r_cast, x_cast, y_cast, p_cast, q_cast] at h2
  linarith

/-- **One shape**: the check means that the disc reaches the node. -/
theorem reach_sound {K : Kind} {a : Param} {node : ℕ} {d : IDisc} (h : reach K a node d = true) : Reach K a.P a.Q node d.X d.Y d.R := by
  unfold reach at h
  unfold Reach
  split at h
  · have h1 := cast_le h
    push_cast at h1
    rw [r_cast, y_cast] at h1
    simp only; linarith
  · have h1 := reachBottom_sound h
    push_cast at h1; rw [p_cast] at h1
    have : a.P * 2 ^ 16 * (a.P * 2 ^ 16) / 2 ^ 32 = a.P ^ 2 := by ring
    rwa [this] at h1
  · have h1 := reachBottom_sound h
    push_cast at h1; rw [p_cast] at h1
    have : 65536 * (a.P * 2 ^ 16) / 2 ^ 32 = a.P := by ring
    rwa [this] at h1
  · have h1 := overlap_sound h
    have e1 : unitDisc.X = 0 := by norm_num [unitDisc, IDisc.X]
    have e2 : unitDisc.Y = 1 := by norm_num [unitDisc, IDisc.Y]
    have e3 : unitDisc.R = 1 := by norm_num [unitDisc, IDisc.R]
    rw [e1, e2, e3] at h1
    simp only; linarith
  · have h1 := reachRight_sound h
    split <;> first | contradiction | skip
    all_goals exact h1
  · have h1 := reachThird_sound h
    split <;> first | contradiction | skip
    all_goals exact h1
  · have h1 := reachLeft_sound h
    split <;> first | contradiction | skip
    all_goals exact h1

/-! ### Cells -/

/-- Three numbers, as real numbers in units `1 / u`. -/
noncomputable def _root_.Malfatti.Cores.Check.Three.real (u : ℝ) (x : Three) : Fin 3 → ℝ := ![x.a / u, x.b / u, x.c / u]

/-- The product of two differences, computed with natural numbers. -/
lemma sub_mul_sub_le (a b u v : ℕ) : ((a : ℝ) - b) * ((u : ℝ) - v) ≤ (((a - b) * (u - v) + (b - a) * (v - u) : ℕ) : ℝ) := by
  have h1 : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
    rcases Nat.le_total a b with h | h
    · have : (a : ℝ) ≤ b := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith
    · push_cast [Nat.cast_sub h]; exact le_rfl
  rcases Nat.le_total b a with h | h <;> rcases Nat.le_total v u with h' | h'
  · push_cast [Nat.cast_sub h, Nat.cast_sub h', Nat.sub_eq_zero_of_le h]; simp
  · push_cast [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le h']
    have a1 : (b : ℝ) ≤ a := by exact_mod_cast h
    have a2 : (u : ℝ) ≤ v := by exact_mod_cast h'
    nlinarith
  · push_cast [Nat.cast_sub h', Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le h']
    have a1 : (a : ℝ) ≤ b := by exact_mod_cast h
    have a2 : (v : ℝ) ≤ u := by exact_mod_cast h'
    nlinarith
  · push_cast [Nat.cast_sub h, Nat.cast_sub h', Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le h']
    exact le_of_eq (by ring)

/-- Division with rounding up. -/
lemma le_div_succ (x : ℕ) {c : ℕ} (hc : 0 < c) : (x : ℝ) ≤ c * ((x / c + 1 : ℕ) : ℝ) := by
  exact_mod_cast (Nat.lt_mul_div_succ x hc).le

/-- The growth for a side at one pair of corners. -/
lemma growSide_right {c m q q' : ℕ} {d d' : IDisc} (hc : 0 < c) :
    -(((q : ℝ) ^ 2 - q' ^ 2) * (((d.y : ℝ) - d.r) - (d'.y - d'.r)) + (q - q') * (-(131072 * d.x) - -(131072 * d'.x))) + (q - q') * (q - q') * m
      ≤ c * (growSide bendRight c m q q' d d' : ℝ) := by
  refine le_trans ?_ (le_div_succ _ hc)
  have h1 := sub_mul_sub_le q q' (0x20000 * d.x + (q + q') * (d'.y + d.r)) (0x20000 * d'.x + (q + q') * (d.y + d'.r))
  have h2 := dist_sq q q'
  have h3 : bendRight q' q d' d = (q' - q) * ((0x20000 * d'.x + (q + q') * (d.y + d'.r)) - (0x20000 * d.x + (q + q') * (d'.y + d.r))) := by
    simp only [bendRight, Nat.add_comm q' q]
  rw [h3]
  simp only [bendRight]
  rw [Nat.cast_add, Nat.cast_mul _ m, h2]
  push_cast at h1 ⊢
  linarith

lemma growSide_left {c m q q' : ℕ} {d d' : IDisc} (hc : 0 < c) :
    -(((q : ℝ) ^ 2 - q' ^ 2) * (((d.y : ℝ) - d.r) - (d'.y - d'.r)) + (q - q') * (131072 * d.x - 131072 * d'.x)) + (q - q') * (q - q') * m
      ≤ c * (growSide bendLeft c m q q' d d' : ℝ) := by
  refine le_trans ?_ (le_div_succ _ hc)
  have h1 := sub_mul_sub_le q q' (0x20000 * d'.x + (q + q') * (d'.y + d.r)) (0x20000 * d.x + (q + q') * (d.y + d'.r))
  have h2 := dist_sq q q'
  have h3 : bendLeft q' q d' d = (q' - q) * ((0x20000 * d.x + (q + q') * (d.y + d'.r)) - (0x20000 * d'.x + (q + q') * (d'.y + d.r))) := by
    simp only [bendLeft, Nat.add_comm q' q]
  rw [h3]
  simp only [bendLeft]
  rw [Nat.cast_add, Nat.cast_mul _ m, h2]
  push_cast at h1 ⊢
  linarith

end Check

end Cores

end Malfatti
