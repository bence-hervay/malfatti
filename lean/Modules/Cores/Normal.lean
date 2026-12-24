import Modules.Cores.Separation
import Modules.Cores.Exchange

/-!
# Normal forms of gaps and of the whole triangle

For each kind of region there is a similarity from the normal form in `LosesG`, `LosesT` to the region, and the gasket discs of the normal form can be placed there.

* `gap_region`: a gap between three nodes that touch each other, at most one of them a side. The nodes are ordered by curvature.
* `Triangle.perm`: the triangle with other names for the corners; `perm_sim`: it is similar to the old one. `whole_placed`: its gasket discs in the old triangle.

Corner regions are in `Modules.Cores.Corner`.
-/

namespace Malfatti

open Triangle LVec TriGap Variational Packing

namespace Cores

variable {T : Triangle} {n : ℕ} {P : Packing T n}

/-! ### Gaps -/

/-- If the curvatures around two gaps are proportional, so are the curvatures of all discs below them. -/
lemma below_curv {G G' : TriGap} {c : ℝ} (hv : ∀ i, G.v i 2 = c * G'.v i 2) (ho : G.o 2 = c * G'.o 2) (p : List (Fin 3)) :
    (G.below p).child 2 = c * (G'.below p).child 2 := by
  have hch : ∀ {G G' : TriGap}, (∀ i, G.v i 2 = c * G'.v i 2) → G.o 2 = c * G'.o 2 → G.child 2 = c * G'.child 2 := fun hv ho => by
    simp only [child, Pi.add_apply, hv, ho]; ring
  induction p generalizing G G' with
  | nil => exact hch hv ho
  | cons i p ih =>
    refine ih (fun j => ?_) ?_
    · by_cases hj : j = i
      · subst hj; rw [sub_v_self, sub_v_self]; exact hch hv ho
      · rw [sub_v_of_ne _ hj, sub_v_of_ne _ hj]; exact hv j
    · simp only [TriGap.sub, Pi.add_apply, hv, ho]; ring

lemma Tri.swap {κ : ℝ} {a b d o : LVec} (h : Tri κ a b d o) : Tri κ b a d o :=
  ⟨h.lower, h.upper, h.bb, h.aa, h.dd, by rw [ip_comm]; exact h.ab, h.bd, h.ad, h.bo, h.ao, h.dO, h.oo⟩

lemma Tri.rot {a b d o : LVec} (h : Tri (-1) a b d o) : Tri (-1) b d a o :=
  ⟨h.lower, h.upper, h.bb, h.dd, h.aa, h.bd, by rw [ip_comm]; exact h.ab, by rw [ip_comm]; exact h.ad, h.bo, h.dO, h.ao, h.oo⟩

lemma Tri.valid {a b d o : LVec} (h : Tri (-1) a b d o) (ha : 0 ≤ a 2) (hb : 0 ≤ b 2) (hd : 0 ≤ d 2) (ho : 0 < o 2) : (TriGap.mk ![a, b, d] o).Valid where
  self i := by fin_cases i; exacts [h.aa, h.bb, h.dd]
  touch i j hij := by
    have ba := (ip_comm b a).trans h.ab
    have da := (ip_comm d a).trans h.ad
    have db := (ip_comm d b).trans h.bd
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    exacts [h.ab, h.ad, ba, h.bd, da, db]
  orth i := by fin_cases i; exacts [h.ao, h.bo, h.dO]
  dual := h.oo
  curv_nonneg i := by fin_cases i; exacts [ha, hb, hd]
  curv_pos := ho

/-- The normal form of a gap has the products of three touching nodes. -/
lemma gapOf_tri {k : ℝ} (s : ℝ) (hk : 0 ≤ k) : Tri (-1) ((gapOf k s).v 0) ((gapOf k s).v 1) ((gapOf k s).v 2) (gapOf k s).o := by
  have h : 1 + k ≠ 0 := by positivity
  constructor
  · norm_num
  · norm_num
  all_goals simp [gapOf, ip]
  all_goals first | ring1 | (field_simp; ring1)

/-- Three nodes in some order that bound a gap with the circle `O`; two of them are discs. -/
structure GapNodes (P : Packing T n) (O : LVec) (a b d : Node n) : Prop where
  tri : Tri (-1) (P.nodeVec a) (P.nodeVec b) (P.nodeVec d) O
  ab : (∃ i, a = .inr i) ∨ ∃ i, b = .inr i
  bd : (∃ i, b = .inr i) ∨ ∃ i, d = .inr i
  da : (∃ i, d = .inr i) ∨ ∃ i, a = .inr i

lemma GapNodes.swap {O : LVec} {a b d : Node n} (h : GapNodes P O a b d) : GapNodes P O b a d := ⟨h.tri.swap, h.ab.symm, h.da.symm, h.bd.symm⟩
lemma GapNodes.rot {O : LVec} {a b d : Node n} (h : GapNodes P O a b d) : GapNodes P O b d a := ⟨h.tri.rot, h.bd, h.da, h.ab⟩

/-- The nodes can be ordered by curvature. -/
lemma GapNodes.sorted {O : LVec} {u v w : Node n} (h : GapNodes P O u v w) : ∃ a b d, GapNodes P O a b d ∧
    (∀ z, (z = a ∨ z = b ∨ z = d) ↔ (z = u ∨ z = v ∨ z = w)) ∧ P.nodeVec a 2 ≤ P.nodeVec d 2 ∧ P.nodeVec d 2 ≤ P.nodeVec b 2 := by
  rcases le_total (P.nodeVec u 2) (P.nodeVec v 2) with h1 | h1 <;> rcases le_total (P.nodeVec v 2) (P.nodeVec w 2) with h2 | h2 <;>
    rcases le_total (P.nodeVec u 2) (P.nodeVec w 2) with h3 | h3
  · exact ⟨u, w, v, h.rot.rot.swap, fun z => by tauto, h1, h2⟩
  · exact ⟨u, w, v, h.rot.rot.swap, fun z => by tauto, h1, h2⟩
  · exact ⟨u, v, w, h, fun z => by tauto, h3, h2⟩
  · exact ⟨w, v, u, h.rot.swap, fun z => by tauto, h3, h1⟩
  · exact ⟨v, w, u, h.rot, fun z => by tauto, h1, h3⟩
  · exact ⟨v, u, w, h.swap, fun z => by tauto, h2, h3⟩
  · exact ⟨w, u, v, h.rot.rot, fun z => by tauto, h2, h1⟩
  · exact ⟨w, u, v, h.rot.rot, fun z => by tauto, h2, h1⟩

section

variable (hr : ∀ i, 0 < (P.disc i).r)

include hr in
/-- The discs below a gap overlap no node that is not on the inner side of its circle. -/
lemma GapNodes.outside {O : LVec} {a b d z : Node n} (h : GapNodes P O a b d) (hO : 0 < O 2) (hz : ip (P.nodeVec z) O ≤ 0) :
    Outside 1 (P.nodeVec z) ⟨![P.nodeVec a, P.nodeVec b, P.nodeVec d], O⟩ := by
  have hv := h.tri.valid (nodeVec_curv_nonneg hr a) (nodeVec_curv_nonneg hr b) (nodeVec_curv_nonneg hr d) hO
  by_cases za : z = a
  · subst za; exact hv.outside_node 0
  by_cases zb : z = b
  · subst zb; exact hv.outside_node 1
  by_cases zd : z = d
  · subst zd; exact hv.outside_node 2
  have h1 := pair_neg hr h.ab za zb
  have h2 := pair_neg hr h.bd zb zd
  have h3 := pair_neg hr h.da zd za
  refine ⟨fun i j hij => ?_, hz, ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals simp; linarith
  · simp only [child, ip_add_right, Matrix.cons_val]
    rcases h.ab with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · linarith [nodeVec_le hr za]
    · linarith [nodeVec_le hr zb]

include hr in
/-- **Gaps are similar to their normal form**, and the gasket discs of the normal form can be placed in the gap. -/
theorem gap_region {u v w : Node n} (t : Triple P u v w) (hp : Pos P u v w) (h1 : (∃ i, u = .inr i) ∨ ∃ i, v = .inr i)
    (h2 : (∃ i, v = .inr i) ∨ ∃ i, w = .inr i) (h3 : (∃ i, w = .inr i) ∨ ∃ i, u = .inr i) {I : Set (Node n)} (hI : ∀ z, z ∈ I ↔ Inner P u v w z) :
    ∃ (x : Fin 3 → Node n) (k s c : ℝ) (φ : LVec → LVec), Set.range x = {u, v, w} ∧ GapShape k s ∧ Sim c φ ∧
      (∀ i, φ ((gapOf k s).v i) = P.nodeVec (x i)) ∧
      ∀ l : List (List (Fin 3)), l.Nodup → Placed P I ((l.map fun p => 1 / ((gapOf k s).below p).child 2).map (· * c⁻¹)) := by
  have hg : GapNodes P (orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w)) u v w := by
    refine ⟨?_, h1, h2, h3⟩
    have := tri_orth (κ := -1) le_rfl (by norm_num) (nodeVec_self hr u) (nodeVec_self hr v) (nodeVec_self hr w) (nodeVec_adj' hr t.uv h1)
      (by rw [ip_comm]; exact nodeVec_adj' hr t.wu h3) (nodeVec_adj' hr t.vw h2)
    rwa [show (2 : ℝ) * (1 - -1)⁻¹ = 1 by norm_num, one_smul] at this
  have hdisc := t.disc
  have hO : 0 < orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w) 2 := hp
  have hI' : ∀ z ∉ I, ip (P.nodeVec z) (orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w)) ≤ 0 := fun z hz => not_lt.1 fun h => hz ((hI z).2 h)
  generalize orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w) = O at hg hO hI'
  obtain ⟨a, b, d, hG, hset, had, hdb⟩ := hg.sorted
  have ka := nodeVec_curv_nonneg hr a
  have kd := nodeVec_curv_nonneg hr d
  -- the smallest node is a disc
  have kb : 0 < P.nodeVec b 2 := by
    rcases hG.ab with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (nodeVec_curv_pos hr i).trans_le (had.trans hdb)
    · exact nodeVec_curv_pos hr i
  have hsq := hG.tri.curv_sq
  have hval := hG.tri.valid ka kb.le kd hO
  generalize ea : P.nodeVec a 2 = ka' at *
  generalize eb : P.nodeVec b 2 = kb' at *
  generalize ed : P.nodeVec d 2 = kd' at *
  generalize eo : O 2 = ko at *
  have hk : 0 ≤ ka' / kb' := div_nonneg ka kb.le
  have hs : 0 < ko / kb' := div_pos hO kb
  have hl : ((ko / kb') ^ 2 - ka' / kb') / (1 + ka' / kb') = kd' / kb' := by
    have : kb' + ka' ≠ 0 := by positivity
    field_simp
    linear_combination hsq
  have hsq' : (ko / kb') ^ 2 = ka' / kb' * (kd' / kb') + ka' / kb' + kd' / kb' := by
    field_simp; linear_combination hsq
  have hkl : ka' / kb' ≤ kd' / kb' := div_le_div_of_nonneg_right had kb.le
  have hl1 : kd' / kb' ≤ 1 := (div_le_one kb).2 hdb
  have h' := gapOf_tri (ko / kb') hk
  have c0 : (gapOf (ka' / kb') (ko / kb')).v 0 2 = ka' / kb' := rfl
  have c1 : (gapOf (ka' / kb') (ko / kb')).v 1 2 = 1 := rfl
  have c2 : (gapOf (ka' / kb') (ko / kb')).v 2 2 = kd' / kb' := hl
  have co : (gapOf (ka' / kb') (ko / kb')).o 2 = ko / kb' := rfl
  have e0 : P.nodeVec a 2 = kb' * (gapOf (ka' / kb') (ko / kb')).v 0 2 := by rw [c0, ea]; field_simp
  have e1 : P.nodeVec b 2 = kb' * (gapOf (ka' / kb') (ko / kb')).v 1 2 := by rw [c1, eb, mul_one]
  have e2 : P.nodeVec d 2 = kb' * (gapOf (ka' / kb') (ko / kb')).v 2 2 := by rw [c2, ed]; field_simp
  have e3 : O 2 = kb' * (gapOf (ka' / kb') (ko / kb')).o 2 := by rw [co, eo]; field_simp
  refine ⟨![a, b, d], ka' / kb', ko / kb', kb', _, ?_, ⟨hk, hs, ?_, ?_⟩, h'.sim hG.tri kb e0 e1 e2 (by rw [co]; exact hs) (by rw [eo]; exact hO), ?_, ?_⟩
  · ext z
    have := hset z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, ← this]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (h | h | h)
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
  · rw [hsq']; nlinarith
  · rw [hsq']; nlinarith
  · intro i; fin_cases i
    · exact h'.move_a
    · exact h'.move_b
    · exact h'.move_d
  · intro l hl
    have hcurv : ∀ p, ((TriGap.mk ![P.nodeVec a, P.nodeVec b, P.nodeVec d] O).below p).child 2
        = kb' * ((gapOf (ka' / kb') (ko / kb')).below p).child 2 :=
      below_curv (by intro i; fin_cases i; exacts [e0, e1, e2]) e3
    have hV := fun p => hval.below p
    refine ⟨List (Fin 3), fun p => toDisc ((TriGap.mk ![P.nodeVec a, P.nodeVec b, P.nodeVec d] O).below p).child, l, hl, ?_, fun p _ => ?_,
      fun p _ q _ hpq => ?_⟩
    · rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      show 1 / _ * kb'⁻¹ = 1 / _
      rw [hcurv, one_div, one_div, mul_inv, mul_comm]
    · refine ⟨toDisc_r_pos (hV p).child_curv_pos, fun z hz => ?_⟩
      rw [ofDisc_toDisc (hV p).child_self (hV p).child_curv_pos]
      exact (hG.outside hr (by rw [eo]; exact hO) (hI' z hz)).below p
    · rw [← ip_ofDisc_le_iff (toDisc_r_pos (hV p).child_curv_pos) (toDisc_r_pos (hV q).child_curv_pos),
        ofDisc_toDisc (hV p).child_self (hV p).child_curv_pos, ofDisc_toDisc (hV q).child_self (hV q).child_curv_pos]
      exact hval.below_ne hpq

end

/-! ### Other names for the corners of a triangle -/

/-- Rename the corners. -/
def _root_.Malfatti.Triangle.perm (T : Triangle) (σ : Equiv.Perm (Fin 3)) : Triangle where
  t i := T.t (σ i)
  pos i := T.pos _
  lt_one i := T.lt_one _
  angle_sum := by
    have h1 := Equiv.sum_comp σ T.t
    have h2 := Equiv.sum_comp σ fun i => T.t i ^ 2
    have h3 := T.angle_sum
    simp only [Fin.sum_univ_three] at h1 h2
    have h4 : (T.t (σ 0) + T.t (σ 1) + T.t (σ 2)) ^ 2 = (T.t 0 + T.t 1 + T.t 2) ^ 2 := by rw [h1]
    linear_combination h3 + (1 / 2 : ℝ) * h4 - (1 / 2 : ℝ) * h2

@[simp] lemma perm_t (T : Triangle) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : (T.perm σ).t i = T.t (σ i) := rfl

/-- One may assume `t 0 ≤ t 2 ≤ t 1`. -/
lemma exists_perm_sorted (T : Triangle) : ∃ σ : Equiv.Perm (Fin 3), (T.perm σ).t 0 ≤ (T.perm σ).t 2 ∧ (T.perm σ).t 2 ≤ (T.perm σ).t 1 := by
  have h := Tuple.monotone_sort T.t
  refine ⟨(Equiv.swap 1 2).trans (Tuple.sort T.t), ?_, ?_⟩
  · have := h (show (0 : Fin 3) ≤ 1 by decide)
    simpa [Equiv.swap_apply_of_ne_of_ne] using this
  · have := h (show (1 : Fin 3) ≤ 2 by decide)
    simpa using this

/-- Rename the corners in a label. -/
def renLabel (σ : Equiv.Perm (Fin 3)) : GasketLabel → GasketLabel
  | .incircle => .incircle
  | .chain i j => .chain (σ i) j
  | .gap i b j p => .gap (σ i) b j p

lemma renLabel_injective (σ : Equiv.Perm (Fin 3)) : Function.Injective (renLabel σ) := by
  rintro (_ | ⟨i, j⟩ | ⟨i, b, j, p⟩) (_ | ⟨k, l⟩ | ⟨k, c, l, q⟩) h <;> simp_all [renLabel]

lemma rootGap_curv (T : Triangle) (i : Fin 3) (b : Bool) (j : ℕ) : (T.rootGap i b j).v 0 2 = 0 ∧ (T.rootGap i b j).v 1 2 = 1 / T.t i ^ (2 * j) ∧
    (T.rootGap i b j).v 2 2 = 1 / T.t i ^ (2 * (j + 1)) ∧ (T.rootGap i b j).o 2 = 1 / (T.t i * T.t i ^ (2 * j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rootGap, ofSide, ofDisc, chainDisc, dualDisc]

/-- The radius of a gasket disc depends only on the angle at its corner. -/
lemma renLabel_r (T : Triangle) (σ : Equiv.Perm (Fin 3)) (a : GasketLabel) : ((renLabel σ a).disc T).r = (a.disc (T.perm σ)).r := by
  rcases a with _ | ⟨i, j⟩ | ⟨i, b, j, p⟩
  · simp only [renLabel, GasketLabel.disc]
  · simp only [renLabel, GasketLabel.disc, chainDisc, cornerDisc_r, perm_t]
  · obtain ⟨h0, h1, h2, h3⟩ := rootGap_curv T (σ i) b j
    obtain ⟨g0, g1, g2, g3⟩ := rootGap_curv (T.perm σ) i b j
    have h := below_curv (G := T.rootGap (σ i) b j) (G' := (T.perm σ).rootGap i b j) (c := 1)
      (by
        intro k; rw [one_mul]; fin_cases k
        · exact h0.trans g0.symm
        · exact h1.trans g1.symm
        · exact h2.trans g2.symm) (by rw [one_mul]; exact h3.trans g3.symm) p
    simp only [renLabel, GasketLabel.disc, toDisc, h, one_mul]

/-- The normals of the renamed triangle, in a suitable orthonormal basis `e`, `f`. -/
lemma perm_normal (T : Triangle) (σ : Equiv.Perm (Fin 3)) : ∃ e f : ℝ × ℝ, dot e e = 1 ∧ dot f f = 1 ∧ dot e f = 0 ∧
    ∀ k, T.normal (σ k) = (((T.perm σ).normal k).1 * e.1 + ((T.perm σ).normal k).2 * f.1, ((T.perm σ).normal k).1 * e.2 + ((T.perm σ).normal k).2 * f.2) := by
  have hn := T.dot_normal_self (σ 0)
  have hd1 := T.dot_normal_opp_next (σ 0)
  have hd2 := T.dot_normal_opp_prev (σ 0)
  have hc1 := T.cross_normal_succ (σ 0)
  have hc2 := T.cross_normal_next_corner (σ 0)
  have hne : σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 2 := ⟨σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide)⟩
  have hcases : (σ 1 = σ 0 + 1 ∧ σ 2 = σ 0 + 2) ∨ (σ 1 = σ 0 + 2 ∧ σ 2 = σ 0 + 1) := by
    generalize σ 0 = a at *; generalize σ 1 = b at *; generalize σ 2 = c at *
    clear hn hd1 hd2 hc1 hc2
    revert a b c; decide
  have n0 : (T.perm σ).normal 0 = (1, 0) := rfl
  have n1 : (T.perm σ).normal 1 = (cos4 (T.t (σ 2)), sin4 (T.t (σ 2))) := rfl
  have n2 : (T.perm σ).normal 2 = (cos4 (T.t (σ 1)), -sin4 (T.t (σ 1))) := rfl
  simp only [dot, cross] at hn hd1 hd2 hc1 hc2
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨T.normal (σ 0), (-(T.normal (σ 0)).2, (T.normal (σ 0)).1), hn, by simp only [dot]; linarith, by simp only [dot]; ring, fun k => ?_⟩
    fin_cases k
    · show T.normal (σ 0) = _
      rw [show (T.perm σ).normal ((fun i => i) ⟨0, by decide⟩) = (1, 0) from rfl]; simp
    · show T.normal (σ 1) = _
      rw [show (T.perm σ).normal ((fun i => i) ⟨1, by decide⟩) = _ from n1, h1, h2]
      refine Prod.ext ?_ ?_ <;> simp only [← hd1, ← hc1]
      · linear_combination (-(T.normal (σ 0 + 1)).1) * hn
      · linear_combination (-(T.normal (σ 0 + 1)).2) * hn
    · show T.normal (σ 2) = _
      rw [show (T.perm σ).normal ((fun i => i) ⟨2, by decide⟩) = _ from n2, h1, h2]
      refine Prod.ext ?_ ?_ <;> simp only [← hd2, ← hc2]
      · linear_combination (-(T.normal (σ 0 + 2)).1) * hn
      · linear_combination (-(T.normal (σ 0 + 2)).2) * hn
  · refine ⟨T.normal (σ 0), ((T.normal (σ 0)).2, -(T.normal (σ 0)).1), hn, by simp only [dot]; linarith, by simp only [dot]; ring, fun k => ?_⟩
    fin_cases k
    · show T.normal (σ 0) = _
      rw [show (T.perm σ).normal ((fun i => i) ⟨0, by decide⟩) = (1, 0) from rfl]; simp
    · show T.normal (σ 1) = _
      rw [show (T.perm σ).normal ((fun i => i) ⟨1, by decide⟩) = _ from n1, h1, h2]
      refine Prod.ext ?_ ?_ <;> simp only [← hd2, ← hc2]
      · linear_combination (-(T.normal (σ 0 + 2)).1) * hn
      · linear_combination (-(T.normal (σ 0 + 2)).2) * hn
    · show T.normal (σ 2) = _
      rw [show (T.perm σ).normal ((fun i => i) ⟨2, by decide⟩) = _ from n2, h1, h2]
      refine Prod.ext ?_ ?_ <;> simp only [← hd1, ← hc1]
      · linear_combination (-(T.normal (σ 0 + 1)).1) * hn
      · linear_combination (-(T.normal (σ 0 + 1)).2) * hn

/-- **The renamed triangle is similar to the old one.** -/
theorem perm_sim (T : Triangle) (σ : Equiv.Perm (Fin 3)) :
    ∃ φ, Sim 1 φ ∧ ∀ k, φ (ofSide ((T.perm σ).normal k) 1) = ofSide (T.normal (σ k)) 1 := by
  obtain ⟨e, f, h1, h2, h3, h⟩ := perm_normal T σ
  simp only [dot] at h1 h2 h3
  refine ⟨fun x => ![x 0 * e.1 + x 1 * f.1, x 0 * e.2 + x 1 * f.2, x 2, x 3], ⟨one_pos, fun x y => ?_, fun x => ?_⟩, fun k => ?_⟩
  · simp only [ip, Matrix.cons_val]
    linear_combination (x 0 * y 0) * h1 + (x 1 * y 1) * h2 + (x 0 * y 1 + x 1 * y 0) * h3
  · simp
  · rw [h k]; simp [ofSide]

/-- The gasket discs of the renamed triangle can be placed in the old one. -/
lemma whole_placed (P : Packing T n) (σ : Equiv.Perm (Fin 3)) {I : Set (Node n)} (hI : ∀ i, .inr i ∈ I) {l : List GasketLabel} (hl : l.Nodup) :
    Placed P I ((l.map fun a => (a.disc (T.perm σ)).r).map (· * (1 : ℝ)⁻¹)) := by
  refine ⟨GasketLabel, fun a => (renLabel σ a).disc T, l, hl, ?_, fun a _ => ⟨GasketLabel.disc_r_pos T _, ?_⟩, fun a _ b _ hab => ?_⟩
  · rw [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    rw [renLabel_r]; simp
  · rintro (s | i) hz
    · exact (ip_ofSide_le_iff _ _ (GasketLabel.disc_r_pos T _)).2 (GasketLabel.disc_inside T _ s)
    · exact absurd (hI i) hz
  · exact GasketLabel.disc_noOverlap T ((renLabel_injective σ).ne hab)

end Cores

end Malfatti
