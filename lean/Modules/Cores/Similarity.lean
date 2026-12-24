import Modules.Cores.Dual
import Modules.Cores.Core

/-!
# Similarities

A similarity of the plane (with reflections) acts on Lorentz vectors: it keeps the product `ip` and multiplies curvatures by a constant `c`. This is all that is needed here
(`Sim c φ`); rotations, translations and angles do not occur. `Sim.disc` is the action on discs, also those of radius `0`: it multiplies radii by `c⁻¹` and keeps `Overlap` and `Reaches`.

* `LosesIn.map`: a similarity may be applied to the discs in `LosesIn`.
* `Tri.sim`: if three nodes and three other nodes have the same products, and proportional curvatures, there is a similarity from the first to the second.
-/

namespace Malfatti

open LVec

namespace Cores

/-- `φ` keeps the Lorentz product and multiplies curvatures by `c`. -/
structure Sim (c : ℝ) (φ : LVec → LVec) : Prop where
  c_pos : 0 < c
  ip_map : ∀ x y, ip (φ x) (φ y) = ip x y
  curv : ∀ x, φ x 2 = c * x 2

/-- The vector of a disc, multiplied by the radius. It also exists for discs of radius `0`. -/
def discVec (E : Disc) : LVec := ![E.x, E.y, 1, E.x ^ 2 + E.y ^ 2 - E.r ^ 2]

lemma discVec_self (E : Disc) : ip (discVec E) (discVec E) = E.r ^ 2 := by simp [ip, discVec]; ring

lemma reaches_iff (v : LVec) (E : Disc) : Reaches v E ↔ -E.r ≤ ip v (discVec E) := by
  have : ip v (discVec E) = v 0 * E.x + v 1 * E.y - (v 2 * (E.x ^ 2 + E.y ^ 2 - E.r ^ 2) + v 3) / 2 := by simp [ip, discVec]
  rw [this]; rfl

lemma overlap_iff (D E : Disc) : Overlap D E ↔ -(D.r * E.r) ≤ ip (discVec D) (discVec E) := by
  have : ip (discVec D) (discVec E) = (D.r ^ 2 + E.r ^ 2 - ((D.x - E.x) ^ 2 + (D.y - E.y) ^ 2)) / 2 := by simp [ip, discVec]; ring
  rw [this]; unfold Overlap
  constructor <;> intro h <;> nlinarith

/-- To reach a disc is to overlap it. -/
lemma reaches_ofDisc {D E : Disc} (hD : 0 < D.r) : Reaches (ofDisc D) E ↔ Overlap D E := by
  have : ofDisc D = D.r⁻¹ • discVec D := by
    funext k; fin_cases k <;> simp [ofDisc, discVec] <;> ring
  rw [reaches_iff, overlap_iff, this, ip_smul_left, ← mul_le_mul_iff_right₀ hD, mul_inv_cancel_left₀ hD.ne', mul_neg]

lemma reaches_ofSide (m : ℝ × ℝ) (E : Disc) : Reaches (ofSide m 1) E ↔ 1 ≤ dot m E.centre + E.r := by
  unfold Reaches
  simp only [ofSide, dot, Disc.centre, Matrix.cons_val]
  constructor <;> intro h <;> linarith

namespace Sim

variable {c : ℝ} {φ : LVec → LVec}

/-- The action on discs. -/
noncomputable def disc (c : ℝ) (φ : LVec → LVec) (E : Disc) : Disc := ⟨c⁻¹ * φ (discVec E) 0, c⁻¹ * φ (discVec E) 1, E.r * c⁻¹⟩

lemma discVec_disc (h : Sim c φ) (E : Disc) : discVec (disc c φ E) = c⁻¹ • φ (discVec E) := by
  have hc := h.c_pos.ne'
  have h2 : φ (discVec E) 2 = c := by rw [h.curv]; simp [discVec]
  have h1 : ip (φ (discVec E)) (φ (discVec E)) = E.r ^ 2 := by rw [h.ip_map, discVec_self]
  have h3 : φ (discVec E) 0 ^ 2 + φ (discVec E) 1 ^ 2 - E.r ^ 2 = c * φ (discVec E) 3 := by
    unfold ip at h1; rw [h2] at h1; linarith
  funext k; fin_cases k
  · simp [discVec, disc]
  · simp [discVec, disc]
  · show (1 : ℝ) = c⁻¹ * φ (discVec E) 2
    rw [h2, inv_mul_cancel₀ hc]
  · show (c⁻¹ * φ (discVec E) 0) ^ 2 + (c⁻¹ * φ (discVec E) 1) ^ 2 - (E.r * c⁻¹) ^ 2 = c⁻¹ * φ (discVec E) 3
    have : (c⁻¹ * φ (discVec E) 0) ^ 2 + (c⁻¹ * φ (discVec E) 1) ^ 2 - (E.r * c⁻¹) ^ 2
        = c⁻¹ ^ 2 * (φ (discVec E) 0 ^ 2 + φ (discVec E) 1 ^ 2 - E.r ^ 2) := by ring
    rw [this, h3]; field_simp

lemma reaches (h : Sim c φ) {v : LVec} {E : Disc} (hv : Reaches v E) : Reaches (φ v) (disc c φ E) := by
  rw [reaches_iff] at hv ⊢
  rw [h.discVec_disc, ip_smul_right, h.ip_map]
  have := mul_le_mul_of_nonneg_left hv (inv_pos.2 h.c_pos).le
  simp only [disc]; linarith

lemma overlap (h : Sim c φ) {D E : Disc} (hv : Overlap D E) : Overlap (disc c φ D) (disc c φ E) := by
  rw [overlap_iff] at hv ⊢
  rw [h.discVec_disc, h.discVec_disc, ip_smul_right, ip_smul_left, h.ip_map]
  have := mul_le_mul_of_nonneg_left hv (mul_pos (inv_pos.2 h.c_pos) (inv_pos.2 h.c_pos)).le
  simp only [disc]; linarith

end Sim

/-- **Similarities may be applied to a certificate.** -/
theorem LosesIn.map {c : ℝ} {φ : LVec → LVec} (h : Sim c φ) {V : Fin 3 → LVec} {R : List ℝ → Prop} {L : Leaf} {N : ℕ} (hl : LosesIn V R L N) :
    LosesIn (fun i => φ (V i)) (fun g => ∃ g₀, R g₀ ∧ g = g₀.map (· * c⁻¹)) L N := by
  obtain ⟨E, F, τ, g, hE, he, hF, hτ, hg, hlen, hlt⟩ := hl
  have hc : 0 < c⁻¹ := inv_pos.2 h.c_pos
  have hreach : ∀ a D, reach V E a D → reach (fun i => φ (V i)) (fun a => Sim.disc c φ (E a)) a (Sim.disc c φ D) := by
    intro a D ha
    by_cases h3 : a < 3
    · rw [reach_outer h3] at ha ⊢; exact h.reaches ha
    · rw [reach_inner (not_lt.1 h3)] at ha ⊢; exact h.overlap ha
  refine ⟨fun a => Sim.disc c φ (E a), fun t => (F t).map (Sim.disc c φ), τ * c⁻¹ ^ 2, g.map (· * c⁻¹),
    fun a h3 ha => mul_nonneg (hE a h3 ha) hc.le, fun e hm => ⟨fun h3 => hreach _ _ ((he e hm).1 h3), fun h3 => hreach _ _ ((he e hm).2 h3)⟩,
    fun t ht => ⟨(hF t ht).1.map (fun E hE => mul_nonneg hE hc.le) (fun D E => h.overlap) (hreach _) (hreach _) (hreach _),
      (hF t ht).2.map fun _ => rfl⟩, by positivity, ⟨g, hg, rfl⟩, by rw [List.length_map, hlen], ?_⟩
  have e1 : ((List.range L.k).map fun i => (Sim.disc c φ (E (i + 3))).r ^ 2).sum = ((List.range L.k).map fun i => (E (i + 3)).r ^ 2).sum * c⁻¹ ^ 2 := by
    rw [← List.sum_map_mul_right]; simp only [Sim.disc, mul_pow]
  have e2 : (L.faces.map fun t => ((F t).map (Sim.disc c φ)).extra (τ * c⁻¹ ^ 2)).sum = (L.faces.map fun t => (F t).extra τ).sum * c⁻¹ ^ 2 := by
    rw [← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun t _ => Fill.extra_map τ (fun _ => rfl) (F t))
  have e3 : ((g.map (· * c⁻¹)).map (· ^ 2)).sum = (g.map (· ^ 2)).sum * c⁻¹ ^ 2 := by
    rw [← List.sum_map_mul_right, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x _ => mul_pow x _ 2)
  rw [e1, e2, e3]
  have := mul_lt_mul_of_pos_right hlt (pow_pos hc 2)
  linarith

/-! ### Similarities from three nodes to three nodes -/

namespace Tri

variable {κ : ℝ} {a b d o a' b' d' o' : LVec}

/-- The curvature of the orthogonal circle. -/
lemma curv_sq (h : Tri κ a b d o) : o 2 ^ 2 = (1 - κ)⁻¹ * (2 * (a 2 * b 2 + a 2 * d 2 + b 2 * d 2) + (1 + κ) * d 2 ^ 2) := by
  have e := h.ip_eq ![0, 0, 0, 1] ![0, 0, 0, 1]
  have hinf : ∀ y : LVec, ip ![0, 0, 0, 1] y = -(y 2) / 2 := fun y => by simp [ip]; ring
  simp only [gramRest, hinf] at e
  simp only [Matrix.cons_val] at e
  linear_combination (-4) * e

/-- The linear map from `a'`, `b'`, `d'`, `o'` to `a`, `b`, `d`, `o`. -/
noncomputable def move (κ : ℝ) (a' b' d' o' a b d o x : LVec) : LVec :=
  (-(1 - κ)⁻¹ * (ip x b' + ip x d')) • a + (-(1 - κ)⁻¹ * (ip x a' + ip x d')) • b
      + (-(1 - κ)⁻¹ * (ip x a' + ip x b' + (1 + κ) * ip x d')) • d + ip x o' • o

/-- **Three nodes with the same products and proportional curvatures are similar.** -/
theorem sim (h' : Tri κ a' b' d' o') (h : Tri κ a b d o) {c : ℝ} (hc : 0 < c) (ha : a 2 = c * a' 2) (hb : b 2 = c * b' 2) (hd : d 2 = c * d' 2)
    (ho' : 0 < o' 2) (ho : 0 < o 2) : Sim c (move κ a' b' d' o' a b d o) where
  c_pos := hc
  ip_map x y := by
    have hk : (1 - κ)⁻¹ * (1 - κ) = 1 := inv_mul_cancel₀ (by linarith [h.upper])
    have ba : ip b a = κ := by rw [ip_comm]; exact h.ab
    have da : ip d a = -1 := by rw [ip_comm]; exact h.ad
    have db : ip d b = -1 := by rw [ip_comm]; exact h.bd
    have oa : ip o a = 0 := by rw [ip_comm]; exact h.ao
    have ob : ip o b = 0 := by rw [ip_comm]; exact h.bo
    have od : ip o d = 0 := by rw [ip_comm]; exact h.dO
    have ea : ∀ x, ip (move κ a' b' d' o' a b d o x) a = ip x a' := fun x => by
      simp only [move, ip_add_left, ip_smul_left, h.aa, ba, da, oa]
      linear_combination ip x a' * hk
    have eb : ∀ x, ip (move κ a' b' d' o' a b d o x) b = ip x b' := fun x => by
      simp only [move, ip_add_left, ip_smul_left, h.ab, h.bb, db, ob]
      linear_combination ip x b' * hk
    have ed : ∀ x, ip (move κ a' b' d' o' a b d o x) d = ip x d' := fun x => by
      simp only [move, ip_add_left, ip_smul_left, h.ad, h.bd, h.dd, od]
      linear_combination ip x d' * hk
    have eo : ∀ x, ip (move κ a' b' d' o' a b d o x) o = ip x o' := fun x => by
      simp only [move, ip_add_left, ip_smul_left, h.ao, h.bo, h.dO, h.oo]; ring
    rw [h.ip_eq, h'.ip_eq x y, eo, eo]
    simp only [gramRest, ea, eb, ed]
  curv x := by
    have hO : o 2 = c * o' 2 := by
      refine (pow_left_inj₀ ho.le (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, h.curv_sq, h'.curv_sq, ha, hb, hd]; ring
    have e := congrFun (h'.expand x) 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    simp only [move, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hb, hd, hO]
    linear_combination (-c) * e

lemma move_a (h' : Tri κ a' b' d' o') : move κ a' b' d' o' a b d o a' = a := by
  have hk : 1 - κ ≠ 0 := by linarith [h'.upper]
  simp only [move, h'.aa, h'.ab, h'.ad, h'.ao]
  have e1 : -(1 - κ)⁻¹ * (κ + -1) = 1 := by field_simp; ring
  have e2 : (1 : ℝ) + κ + (1 + κ) * -1 = 0 := by ring
  rw [e1, e2]; simp

lemma move_b (h' : Tri κ a' b' d' o') : move κ a' b' d' o' a b d o b' = b := by
  have hk : 1 - κ ≠ 0 := by linarith [h'.upper]
  have ba : ip b' a' = κ := by rw [ip_comm]; exact h'.ab
  simp only [move, h'.bb, ba, h'.bd, h'.bo]
  have e1 : -(1 - κ)⁻¹ * (κ + -1) = 1 := by field_simp; ring
  have e2 : κ + 1 + (1 + κ) * -1 = 0 := by ring
  rw [e1, e2]; simp

lemma move_d (h' : Tri κ a' b' d' o') : move κ a' b' d' o' a b d o d' = d := by
  have hk : 1 - κ ≠ 0 := by linarith [h'.upper]
  have da : ip d' a' = -1 := by rw [ip_comm]; exact h'.ad
  have db : ip d' b' = -1 := by rw [ip_comm]; exact h'.bd
  simp only [move, h'.dd, da, db, h'.dO]
  have e1 : -(1 - κ)⁻¹ * (-1 + -1 + (1 + κ) * 1) = 1 := by field_simp; ring
  rw [e1]; simp

end Tri

end Cores

end Malfatti
