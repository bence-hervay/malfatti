import Modules.Basic.Incircle
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Existence of an optimal packing

The packings of `n` discs in a triangle form a compact subset of `(ℝ × ℝ × ℝ)ⁿ` (one triple
`(x, y, r)` per disc): it is cut out by finitely many non-strict polynomial inequalities, so it is
closed, and it is bounded because every disc lies in the triangle. The area `∑ rᵢ²` is continuous.
Hence some packing has the largest area (`Packing.exists_optimal`).

This is the starting point of the variational route (Zalgaller–Los', Ninjbat): one studies an
optimal packing and shows, by local improvement arguments, that it has a special form.
-/

namespace Malfatti

namespace Disc

/-- The coordinates `(x, y, r)` of a disc. -/
def toVec (D : Disc) : ℝ × ℝ × ℝ := (D.x, D.y, D.r)

/-- The disc with coordinates `(x, y, r)`. -/
def ofVec (v : ℝ × ℝ × ℝ) : Disc := ⟨v.1, v.2.1, v.2.2⟩

@[simp] lemma ofVec_toVec (D : Disc) : ofVec D.toVec = D := rfl

end Disc

namespace Variational

open Triangle

variable (T : Triangle)

/-! ### Discs in a triangle have bounded centres -/

/-- The centre of a disc of non-negative radius in the triangle is at most `1` along each normal. -/
lemma dot_le_one {D : Disc} (hD : D.Inside T) (hr : 0 ≤ D.r) (k : Fin 3) :
    dot (T.normal k) D.centre ≤ 1 := by
  have := hD k; linarith

/-- The `x`-coordinate of a disc in the triangle is bounded. Side `0` has normal `(1, 0)`, and the
other two sides balance it with the positive weights `sin (4 φᵢ)`. -/
lemma x_bounds {D : Disc} (hD : D.Inside T) (hr : 0 ≤ D.r) :
    -((sin4 (T.t 1) + sin4 (T.t 2)) / sin4 (T.t 0)) ≤ D.x ∧ D.x ≤ 1 := by
  have w0 := sin4_pos (T.pos 0) (T.lt_one 0)
  have w1 := sin4_pos (T.pos 1) (T.lt_one 1)
  have w2 := sin4_pos (T.pos 2) (T.lt_one 2)
  have h0 := dot_le_one T hD hr 0
  have h1 := mul_le_mul_of_nonneg_left (dot_le_one T hD hr 1) w1.le
  have h2 := mul_le_mul_of_nonneg_left (dot_le_one T hD hr 2) w2.le
  have bal := T.weighted_normals_fst
  have bal' := T.weighted_normals_snd
  simp only [dot, Disc.centre, normal_zero] at h0 h1 h2 bal bal' ⊢
  constructor
  · rw [neg_le, le_div_iff₀ w0]
    have e : sin4 (T.t 0) * D.x = -(sin4 (T.t 1) * ((T.normal 1).1 * D.x + (T.normal 1).2 * D.y)
        + sin4 (T.t 2) * ((T.normal 2).1 * D.x + (T.normal 2).2 * D.y)) := by
      linear_combination D.x * bal + D.y * bal'
    nlinarith
  · linarith

/-- `|cos (4 φ)| ≤ 1`. -/
lemma abs_cos4_le_one (t : ℝ) : |cos4 t| ≤ 1 := by
  have := cos4_sq_add_sin4_sq t
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (sin4 t), sq_nonneg (cos4 t + 1), sq_nonneg (cos4 t - 1)]

/-- The centres of discs in the triangle lie in a fixed square. -/
lemma exists_bound : ∃ K : ℝ, ∀ D : Disc, D.Inside T → 0 ≤ D.r → |D.x| ≤ K ∧ |D.y| ≤ K := by
  set X := 1 + (sin4 (T.t 1) + sin4 (T.t 2)) / sin4 (T.t 0)
  have w0 := sin4_pos (T.pos 0) (T.lt_one 0)
  have w1 := sin4_pos (T.pos 1) (T.lt_one 1)
  have w2 := sin4_pos (T.pos 2) (T.lt_one 2)
  have hX0 : 1 ≤ X := by have : 0 ≤ (sin4 (T.t 1) + sin4 (T.t 2)) / sin4 (T.t 0) := by positivity
                         linarith
  have hx : ∀ D : Disc, D.Inside T → 0 ≤ D.r → |D.x| ≤ X := fun D hD hr => by
    obtain ⟨l, u⟩ := x_bounds T hD hr
    rw [abs_le]; constructor <;> linarith
  refine ⟨X + (1 + X) / sin4 (T.t 1) + (1 + X) / sin4 (T.t 2), fun D hD hr => ⟨?_, ?_⟩⟩
  · have : 0 ≤ (1 + X) / sin4 (T.t 1) := by positivity
    have : 0 ≤ (1 + X) / sin4 (T.t 2) := by positivity
    linarith [hx D hD hr]
  · have hxD := hx D hD hr
    have h1 := dot_le_one T hD hr 1
    have h2 := dot_le_one T hD hr 2
    simp only [dot, Disc.centre, normal_one, normal_two] at h1 h2
    have c1 := abs_cos4_le_one (T.t 2)
    have c2 := abs_cos4_le_one (T.t 1)
    have m1 : |cos4 (T.t 2) * D.x| ≤ X := by
      rw [abs_mul]; nlinarith [abs_nonneg (cos4 (T.t 2)), abs_nonneg D.x]
    have m2 : |cos4 (T.t 1) * D.x| ≤ X := by
      rw [abs_mul]; nlinarith [abs_nonneg (cos4 (T.t 1)), abs_nonneg D.x]
    rw [abs_le] at m1 m2
    have yu : D.y ≤ (1 + X) / sin4 (T.t 2) := by
      rw [le_div_iff₀ w2]; nlinarith
    have yl : -D.y ≤ (1 + X) / sin4 (T.t 1) := by
      rw [le_div_iff₀ w1]; nlinarith
    have : 0 ≤ (1 + X) / sin4 (T.t 1) := by positivity
    have : 0 ≤ (1 + X) / sin4 (T.t 2) := by positivity
    rw [abs_le]; constructor <;> linarith

/-! ### The configuration space -/

/-- Configurations `v : Fin n → ℝ × ℝ × ℝ` (one `(x, y, r)` per disc) that are packings in `T`. -/
def feasible (n : ℕ) : Set (Fin n → ℝ × ℝ × ℝ) :=
  {v | (∀ i, 0 ≤ (Disc.ofVec (v i)).r) ∧ (∀ i, (Disc.ofVec (v i)).Inside T) ∧
    ∀ i j, i ≠ j → (Disc.ofVec (v i)).NoOverlap (Disc.ofVec (v j))}

/-- A packing as a point of the configuration space. -/
def _root_.Malfatti.Packing.toVec {n : ℕ} (P : Packing T n) : Fin n → ℝ × ℝ × ℝ :=
  fun i => (P.disc i).toVec

/-- A point of the configuration space as a packing. -/
def packingOfVec {n : ℕ} (v : Fin n → ℝ × ℝ × ℝ) (hv : v ∈ feasible T n) : Packing T n where
  disc i := Disc.ofVec (v i)
  radius_nonneg := hv.1
  inside := hv.2.1
  noOverlap := fun _ _ h => hv.2.2 _ _ h

lemma toVec_mem_feasible {n : ℕ} (P : Packing T n) : P.toVec ∈ feasible T n :=
  ⟨P.radius_nonneg, P.inside, fun _ _ h => P.noOverlap h⟩

/-- The area as a function on the configuration space. -/
def vecArea {n : ℕ} (v : Fin n → ℝ × ℝ × ℝ) : ℝ := ∑ i, (v i).2.2 ^ 2

lemma vecArea_toVec {n : ℕ} (P : Packing T n) : vecArea P.toVec = P.area := rfl

lemma area_packingOfVec {n : ℕ} (v : Fin n → ℝ × ℝ × ℝ) (hv : v ∈ feasible T n) :
    (packingOfVec T v hv).area = vecArea v := rfl

lemma continuous_vecArea (n : ℕ) : Continuous (vecArea (n := n)) := by
  unfold vecArea; fun_prop

lemma isClosed_feasible (n : ℕ) : IsClosed (feasible T n) := by
  have e : feasible T n =
      (⋂ i, {v : Fin n → ℝ × ℝ × ℝ | 0 ≤ (v i).2.2})
      ∩ (⋂ i, ⋂ k, {v : Fin n → ℝ × ℝ × ℝ |
          (T.normal k).1 * (v i).1 + (T.normal k).2 * (v i).2.1 + (v i).2.2 ≤ 1})
      ∩ (⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {v : Fin n → ℝ × ℝ × ℝ |
          ((v i).2.2 + (v j).2.2) ^ 2 ≤ ((v i).1 - (v j).1) ^ 2 + ((v i).2.1 - (v j).2.1) ^ 2}) := by
    ext v
    simp [feasible, Disc.ofVec, Disc.Inside, Disc.NoOverlap, dot, Disc.centre, and_assoc]
  rw [e]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)

lemma isCompact_feasible (n : ℕ) : IsCompact (feasible T n) := by
  obtain ⟨K, hK⟩ := exists_bound T
  refine (isCompact_Icc (a := fun _ => (-K, -K, 0)) (b := fun _ => (K, K, 1))).of_isClosed_subset
    (isClosed_feasible T n) ?_
  intro v hv
  have hb : ∀ i, |(v i).1| ≤ K ∧ |(v i).2.1| ≤ K := fun i => hK _ (hv.2.1 i) (hv.1 i)
  have hr : ∀ i, (v i).2.2 ≤ 1 := fun i => Disc.radius_le_one (hv.2.1 i)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨h1, h2⟩ := hb i
    rw [abs_le] at h1 h2
    exact ⟨h1.1, h2.1, hv.1 i⟩
  · obtain ⟨h1, h2⟩ := hb i
    rw [abs_le] at h1 h2
    exact ⟨h1.2, h2.2, hr i⟩

lemma feasible_nonempty (n : ℕ) : (feasible T n).Nonempty := by
  refine ⟨fun _ => (0, 0, 0), fun _ => le_rfl, fun _ k => ?_, fun _ _ _ => ?_⟩
  · simp [Disc.ofVec, dot, Disc.centre]
  · simp [Disc.ofVec, Disc.NoOverlap]

end Variational

/-- A packing is **optimal** if no packing of the same number of discs has larger area. -/
def Packing.Optimal {T : Triangle} {n : ℕ} (P : Packing T n) : Prop := ∀ Q : Packing T n, Q.area ≤ P.area

/-- **Existence of an optimal packing.** For every triangle and every `n`, some packing of `n` discs
has the largest total area (compactness of the configuration space). -/
theorem Packing.exists_optimal (T : Triangle) (n : ℕ) : ∃ P : Packing T n, P.Optimal := by
  obtain ⟨v, hv, hmax⟩ := (Variational.isCompact_feasible T n).exists_isMaxOn
    (Variational.feasible_nonempty T n) (Variational.continuous_vecArea n).continuousOn
  exact ⟨Variational.packingOfVec T v hv, fun Q => hmax (Variational.toVec_mem_feasible T Q)⟩

end Malfatti
