import Modules.Cores.Contact

/-!
# What lies inside a region

Let `u`, `v`, `w` be three nodes of an optimal packing that touch each other, not all of them sides. A node `x` is on the *inner side* (`Inner`) of the circle
`orth u v w` through the contact points if `0 < ip x (orth u v w)`. Every other node is on one of the two sides, and nodes that touch are on the same side
(`Triple.inner_of_adj`).

The main result `ContactSurface.within_iff` says that the nodes `Within` a region of the contact surface (a statement about sets of faces) are exactly the nodes on the
inner side of its circle (a statement about coordinates). The proof:

* `third_not_inner`: the face on the right of `u → v` is on the outer side. For `x` next to `u → v` let `q = u + v` be the contact point; the products with `q` are
  negative for all nodes and for the point at infinity, so the nodes next to `u → v` are linearly ordered (`orth_edge`).
* `face_empty`: no node is on the inner side of a face. The faces with a node there would be a set of faces without boundary, so there would be all faces.
* `label_bounds`: so the faces with a node on the inner side of `u → v → w` (and the face `u → v → w` itself, if it is one) are bounded by `u → v → w`.
* Two sets of faces with the same boundary are equal or complementary (`Surface.eq_or_compl`), and the outer face decides between the two.
-/

namespace Malfatti

open Triangle LVec Variational Packing

namespace Cores

/-! ### Angles between sides -/

/-- The inequality `cos4_add_cos4_le` is strict. -/
lemma cos4_add_cos4_lt (a b c : ℝ) (h : a * b + b * c + c * a = 1) (ha0 : 0 < a) (ha : a < 1) (hb : 0 < b) (hc : 0 < c) :
    cos4 b + cos4 c < 1 + cos4 a := by
  rw [← cos4_add_of_rel a b c h]
  have e : 1 + (cos4 b * cos4 c - sin4 b * sin4 c) - (cos4 b + cos4 c)
      = 16 * b * c * (4 * b * c - (1 - b ^ 2) * (1 - c ^ 2)) / ((1 + b ^ 2) ^ 2 * (1 + c ^ 2) ^ 2) := by
    unfold cos4 sin4; field_simp; ring
  have hbc : 1 - b * c < b + c := by nlinarith
  have hbc0 : 0 ≤ 1 - b * c := by nlinarith
  have key : 0 < 4 * b * c - (1 - b ^ 2) * (1 - c ^ 2) := by nlinarith
  have : 0 < 16 * b * c * (4 * b * c - (1 - b ^ 2) * (1 - c ^ 2)) / ((1 + b ^ 2) ^ 2 * (1 + c ^ 2) ^ 2) := by positivity
  linarith

lemma cos4_lt_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : cos4 t < 1 := by
  nlinarith [cos4_sq_add_sin4_sq t, sin4_pos h0 h1]

lemma neg_one_lt_cos4 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : -1 < cos4 t := by
  nlinarith [cos4_sq_add_sin4_sq t, sin4_pos h0 h1]

variable {T : Triangle} {n : ℕ} {P : Packing T n}

lemma dot_normal_bounds {s s' : Fin 3} (h : s ≠ s') : -1 < dot (T.normal s) (T.normal s') ∧ dot (T.normal s) (T.normal s') < 1 := by
  rcases fin3_ne_cases h with rfl | rfl
  · rw [T.dot_normal_succ]; exact ⟨neg_one_lt_cos4 (T.pos _) (T.lt_one _), cos4_lt_one (T.pos _) (T.lt_one _)⟩
  · rw [dot_comm, T.dot_normal_succ]; exact ⟨neg_one_lt_cos4 (T.pos _) (T.lt_one _), cos4_lt_one (T.pos _) (T.lt_one _)⟩

lemma dot_normal_add_lt {s a b : Fin 3} (h1 : s ≠ a) (h2 : s ≠ b) (h3 : a ≠ b) :
    dot (T.normal s) (T.normal a) + dot (T.normal s) (T.normal b) < 1 + dot (T.normal a) (T.normal b) := by
  have key : ∀ i : Fin 3, dot (T.normal i) (T.normal (i + 1)) + dot (T.normal i) (T.normal (i + 2))
      < 1 + dot (T.normal (i + 1)) (T.normal (i + 2)) := fun i => by
    rw [T.dot_normal_opp_next, T.dot_normal_opp_prev, T.dot_normal_corner]
    have := cos4_add_cos4_lt (T.t i) (T.t (i + 1)) (T.t (i + 2))
      (by have := T.angle_sum; fin_cases i <;> simp at this ⊢ <;> linarith) (T.pos i) (T.lt_one i) (T.pos _) (T.pos _)
    linarith
  have hab : (a = s + 1 ∧ b = s + 2) ∨ (a = s + 2 ∧ b = s + 1) := by revert s a b; decide
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key s
  · have := key s; rw [dot_comm (T.normal (s + 2))]; linarith

/-! ### Products of nodes -/

section Nodes

variable (hr : ∀ i, 0 < (P.disc i).r)

include hr in
lemma nodeVec_self (u : Node n) : ip (P.nodeVec u) (P.nodeVec u) = 1 := by
  rcases u with s | i
  · exact (ip_ofSide_ofSide _ _ _ _).trans (T.dot_normal_self s)
  · exact ip_ofDisc_self (hr i)

include hr in
lemma nodeVec_curv_nonneg (u : Node n) : 0 ≤ P.nodeVec u 2 := by
  rcases u with s | i
  · exact le_refl (0 : ℝ)
  · exact (one_div_pos.2 (hr i)).le

include hr in
lemma nodeVec_curv_pos (i : Fin n) : 0 < P.nodeVec (.inr i) 2 := one_div_pos.2 (hr i)

include hr in
/-- A disc does not overlap any other node. -/
lemma nodeVec_le {x : Node n} {i : Fin n} (h : x ≠ .inr i) : ip (P.nodeVec x) (P.nodeVec (.inr i)) ≤ -1 := by
  rcases x with s | j
  · exact (ip_ofSide_le_iff _ _ (hr i)).2 (P.inside i s)
  · exact (ip_ofDisc_le_iff (hr j) (hr i)).2 (P.noOverlap fun e => h (by rw [e]))

include hr in
lemma nodeVec_le' {x : Node n} {i : Fin n} (h : x ≠ .inr i) : ip (P.nodeVec (.inr i)) (P.nodeVec x) ≤ -1 := by
  rw [ip_comm]; exact nodeVec_le hr h

include hr in
lemma nodeVec_adj {x : Node n} {i : Fin n} (h : P.Adj x (.inr i)) : ip (P.nodeVec x) (P.nodeVec (.inr i)) = -1 := by
  rw [ip_comm]; exact nodeVec_touch hr h

include hr in
lemma nodeVec_adj' {x y : Node n} (h : P.Adj x y) (hd : (∃ i, x = .inr i) ∨ ∃ i, y = .inr i) : ip (P.nodeVec x) (P.nodeVec y) = -1 := by
  rcases hd with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [ip_comm]; exact nodeVec_adj hr h.symm
  · exact nodeVec_adj hr h

include hr in
/-- Different nodes: the product is less than `1`, and at least `-1` if they touch. -/
lemma nodeVec_adj_bounds {u v : Node n} (h : P.Adj u v) : -1 ≤ ip (P.nodeVec u) (P.nodeVec v) ∧ ip (P.nodeVec u) (P.nodeVec v) < 1 := by
  rcases u with s | i
  · rcases v with s' | j
    · have := dot_normal_bounds (T := T) h
      rw [show ip (P.nodeVec (.inl s)) (P.nodeVec (.inl s')) = _ from ip_ofSide_ofSide _ _ _ _]
      exact ⟨this.1.le, this.2⟩
    · rw [nodeVec_adj' hr h (Or.inr ⟨j, rfl⟩)]; norm_num
  · rw [nodeVec_adj' hr h (Or.inl ⟨i, rfl⟩)]; norm_num

include hr in
lemma nodeVec_lt_one {x y : Node n} (h : x ≠ y) : ip (P.nodeVec x) (P.nodeVec y) < 1 := by
  rcases x with s | i
  · rcases y with s' | j
    · exact (ip_ofSide_ofSide _ _ _ _).trans_lt (dot_normal_bounds (T := T) fun e => h (by rw [e])).2
    · linarith [nodeVec_le hr h]
  · linarith [nodeVec_le' hr h.symm]

include hr in
/-- The contact point `u + v` of two nodes lies outside of all other nodes. -/
lemma pair_neg {u v x : Node n} (hd : (∃ i, u = .inr i) ∨ ∃ i, v = .inr i) (hu : x ≠ u) (hv : x ≠ v) :
    ip (P.nodeVec x) (P.nodeVec u) + ip (P.nodeVec x) (P.nodeVec v) < 0 := by
  rcases hd with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · linarith [nodeVec_le hr hu, nodeVec_lt_one hr hv]
  · linarith [nodeVec_le hr hv, nodeVec_lt_one hr hu]

end Nodes

/-! ### Three nodes that touch each other -/

/-- Three nodes that touch each other, at least one of them a disc. -/
structure Triple (P : Packing T n) (u v w : Node n) : Prop where
  uv : P.Adj u v
  vw : P.Adj v w
  wu : P.Adj w u
  disc : (∃ i, u = .inr i) ∨ (∃ i, v = .inr i) ∨ ∃ i, w = .inr i

variable (P) in
/-- `x` is on the inner side of the circle through the contact points. -/
def Inner (u v w x : Node n) : Prop := 0 < ip (P.nodeVec x) (orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w))

variable (P) in
/-- `u`, `v`, `w` are anticlockwise. -/
def Pos (u v w : Node n) : Prop := 0 < orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w) 2

lemma inner_cyc (u v w x : Node n) : Inner P v w u x ↔ Inner P u v w x := by unfold Inner; rw [orth_cyc]
lemma pos_cyc (u v w : Node n) : Pos P v w u ↔ Pos P u v w := by unfold Pos; rw [orth_cyc]

namespace Triple

variable {u v w x y : Node n}

lemma cyc (t : Triple P u v w) : Triple P v w u := ⟨t.vw, t.wu, t.uv, by have := t.disc; tauto⟩
lemma swap (t : Triple P u v w) : Triple P v u w := ⟨t.uv.symm, t.wu.symm, t.vw.symm, by have := t.disc; tauto⟩

lemma inner_ne (h : Inner P u v w x) : x ≠ u ∧ x ≠ v ∧ x ≠ w := by
  unfold Inner at h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [ip_orth_left] at h; exact lt_irrefl _ h
  · rw [ip_orth_mid] at h; exact lt_irrefl _ h
  · rw [ip_orth_right] at h; exact lt_irrefl _ h

/-- A property that does not depend on the first node may be shown for triples that end with a disc. -/
lemma induct {Q : Node n → Node n → Node n → Prop} (t : Triple P u v w) (hc : ∀ {u v w}, Q v w u → Q u v w)
    (h : ∀ {u v k}, Triple P u v (.inr k) → Q u v (.inr k)) : Q u v w := by
  rcases t.disc with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hc (h t.cyc)
  · exact hc (hc (h t.cyc.cyc))
  · exact h t

section

variable (hr : ∀ i, 0 < (P.disc i).r)

/-- The product of the first two nodes. -/
noncomputable abbrev κ (P : Packing T n) (u v : Node n) : ℝ := ip (P.nodeVec u) (P.nodeVec v)

include hr in
lemma factor_pos (t : Triple P u v w) : 0 < 2 * (1 - κ P u v)⁻¹ := by
  have := (nodeVec_adj_bounds hr t.uv).2
  have : 0 < (1 - κ P u v)⁻¹ := inv_pos.2 (by linarith)
  linarith

include hr in
/-- The Gram matrix of a triple that ends with a disc. -/
lemma tri {k : Fin n} (t : Triple P u v (.inr k)) : Tri (κ P u v) (P.nodeVec u) (P.nodeVec v) (P.nodeVec (.inr k))
    ((2 * (1 - κ P u v)⁻¹) • orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec (.inr k))) :=
  tri_orth (nodeVec_adj_bounds hr t.uv).1 (nodeVec_adj_bounds hr t.uv).2 (nodeVec_self hr u) (nodeVec_self hr v) (nodeVec_self hr _)
    rfl (nodeVec_adj hr t.wu.symm) (nodeVec_adj hr t.vw)

include hr in
lemma off {j : Fin n} (h1 : u ≠ .inr j) (h2 : v ≠ .inr j) (h3 : w ≠ .inr j) :
    Off (P.nodeVec u) (P.nodeVec v) (P.nodeVec w) (P.nodeVec (.inr j)) :=
  ⟨nodeVec_le' hr h1, nodeVec_le' hr h2, nodeVec_le' hr h3⟩

include hr in
/-- All other nodes, also sides, are far from the three. -/
lemma far {k : Fin n} (t : Triple P u v (.inr k)) (hu : x ≠ u) (hv : x ≠ v) (hk : x ≠ .inr k) :
    Far (κ P u v) (P.nodeVec u) (P.nodeVec v) (P.nodeVec (.inr k)) (P.nodeVec x) := by
  have h3 := nodeVec_le hr hk
  have hbd := pair_neg hr (Or.inr ⟨k, rfl⟩) hv hk
  have had := pair_neg hr (Or.inr ⟨k, rfl⟩) hu hk
  rcases x with s | j
  swap
  · exact (off hr hu.symm hv.symm hk.symm).far (nodeVec_adj_bounds hr t.uv).1
  -- `x` is a side
  by_cases hd : (∃ i, u = .inr i) ∨ ∃ i, v = .inr i
  · have hκ : κ P u v = -1 := nodeVec_adj' hr t.uv hd
    have hab := pair_neg hr hd hu hv
    have hs : ip (P.nodeVec (.inl s)) (P.nodeVec u) + ip (P.nodeVec (.inl s)) (P.nodeVec v) < -1 + 1 := by linarith
    rw [hκ]
    refine ⟨hbd, had, by linarith, ?_⟩
    -- one of the two is a disc
    have : ip (P.nodeVec (.inl s)) (P.nodeVec u) + ip (P.nodeVec (.inl s)) (P.nodeVec v) < 0 := hab
    linarith
  · -- two sides and a disc: the angles of the triangle
    push Not at hd
    rcases u with a | i
    swap; · exact absurd rfl (hd.1 i)
    rcases v with b | i
    swap; · exact absurd rfl (hd.2 i)
    have key := dot_normal_add_lt (T := T) (s := s) (a := a) (b := b) (fun e => hu (by rw [e])) (fun e => hv (by rw [e])) t.uv
    have e1 : ip (P.nodeVec (.inl s)) (P.nodeVec (.inl a)) = dot (T.normal s) (T.normal a) := ip_ofSide_ofSide _ _ _ _
    have e2 : ip (P.nodeVec (.inl s)) (P.nodeVec (.inl b)) = dot (T.normal s) (T.normal b) := ip_ofSide_ofSide _ _ _ _
    have e3 : κ P (.inl a) (.inl b) = dot (T.normal a) (T.normal b) := ip_ofSide_ofSide _ _ _ _
    have hκ := nodeVec_adj_bounds hr t.uv
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + κ P (.inl a) (.inl b) by linarith [hκ.1])
    refine ⟨hbd, had, ?_, ?_⟩
    · rw [e1, e2]; rw [e3] at h4 ⊢; linarith
    · rw [e1, e2]; rw [e3] at h4 ⊢; linarith

include hr in
/-- **Sides are never on the inner side.** -/
lemma side_not_inner (t : Triple P u v w) (hp : Pos P u v w) (s : Fin 3) : ¬ Inner P u v w (.inl s) := by
  suffices h : Pos P u v w → Inner P u v w (.inl s) → False from h hp
  refine t.induct (Q := fun u v w => Pos P u v w → Inner P u v w (.inl s) → False)
    (fun h h1 h2 => h ((pos_cyc _ _ _).2 h1) ((inner_cyc _ _ _ _).2 h2)) fun {u v k} t hp hin => ?_
  obtain ⟨h1, h2, h3⟩ := inner_ne hin
  have hf := t.factor_pos hr
  have := (t.tri hr).side_neg (t.far hr h1 h2 h3) rfl (nodeVec_curv_nonneg hr _) (nodeVec_curv_nonneg hr _) (nodeVec_curv_pos hr k)
    (mul_pos hf hp)
  rw [ip_smul_right] at this
  exact absurd (mul_pos hf hin) this.asymm

include hr in
/-- A disc is on the inner or on the outer side. -/
lemma inner_or {j : Fin n} (t : Triple P u v w) (h1 : u ≠ .inr j) (h2 : v ≠ .inr j) (h3 : w ≠ .inr j) :
    Inner P u v w (.inr j) ∨ ip (P.nodeVec (.inr j)) (orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w)) < 0 := by
  suffices h : ip (P.nodeVec (.inr j)) (orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w)) ≠ 0 from (lt_or_gt_of_ne h).symm
  refine t.induct (Q := fun u v w => u ≠ .inr j → v ≠ .inr j → w ≠ .inr j →
      ip (P.nodeVec (.inr j)) (orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w)) ≠ 0)
    (fun h h1 h2 h3 => by rw [← orth_cyc]; exact h h2 h3 h1) (fun {u v k} t h1 h2 h3 h0 => ?_) h1 h2 h3
  exact (t.tri hr).ne_zero (nodeVec_self hr _) (off hr h1 h2 h3) (by rw [ip_smul_right, h0, mul_zero])

include hr in
/-- **Contacts do not cross the circle.** -/
lemma inner_of_adj (t : Triple P u v w) (hp : Pos P u v w) (hxy : P.Adj x y) (h1 : y ≠ u) (h2 : y ≠ v) (h3 : y ≠ w)
    (hx : Inner P u v w x) : Inner P u v w y := by
  rcases x with s | j
  · exact absurd hx (t.side_not_inner hr hp s)
  refine t.induct (Q := fun u v w => y ≠ u → y ≠ v → y ≠ w → Inner P u v w (.inr j) → Inner P u v w y)
    (fun h h1 h2 h3 hx => (inner_cyc _ _ _ _).1 (h h2 h3 h1 ((inner_cyc _ _ _ _).2 hx))) (fun {u v k} t h1 h2 h3 hx => ?_) h1 h2 h3 hx
  obtain ⟨g1, g2, g3⟩ := inner_ne hx
  have hf := t.factor_pos hr
  have := (t.tri hr).same_side (off hr g1.symm g2.symm g3.symm) (t.far hr h1 h2 h3) (nodeVec_adj' hr hxy (Or.inl ⟨j, rfl⟩))
  rw [ip_smul_right, ip_smul_right] at this
  exact pos_of_mul_pos_right (pos_of_mul_pos_right this (mul_pos hf hx).le) hf.le

include hr in
/-- Three nodes are anticlockwise or clockwise. -/
lemma pos_or (t : Triple P u v w) : Pos P u v w ∨ Pos P v u w := by
  suffices h : orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w) 2 ≠ 0 by
    rcases lt_or_gt_of_ne h with h | h
    · right; unfold Pos; rw [orth_swap]; exact neg_pos.2 h
    · exact Or.inl h
  refine t.induct (Q := fun u v w => orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec w) 2 ≠ 0)
    (fun h => by rw [← orth_cyc]; exact h) fun {u v k} t h0 => ?_
  -- the product of the point at infinity with itself is `0`
  have e := (t.tri hr).ip_eq ![0, 0, 0, 1] ![0, 0, 0, 1]
  have hinf : ∀ y : LVec, ip ![0, 0, 0, 1] y = -(y 2) / 2 := fun y => by simp [ip]; ring
  simp only [gramRest, hinf, Pi.smul_apply, smul_eq_mul, h0] at e
  have hκ := nodeVec_adj_bounds hr t.uv
  have hk := nodeVec_curv_pos hr k
  have hu := nodeVec_curv_nonneg hr u
  have hv := nodeVec_curv_nonneg hr v
  have hs : 0 < (1 + κ P u v) * P.nodeVec (.inr k) 2 + (P.nodeVec u 2 + P.nodeVec v 2) := by
    rcases u with a | i
    · rcases v with b | i
      · have : -1 < κ P (.inl a) (.inl b) := (dot_normal_bounds (T := T) t.uv).1.trans_eq (ip_ofSide_ofSide _ _ _ _).symm
        have := mul_pos (show 0 < 1 + κ P (.inl a) (.inl b) by linarith) hk
        linarith
      · have := nodeVec_curv_pos hr i
        have := mul_nonneg (show 0 ≤ 1 + κ P (.inl a) (.inr i) by linarith) hk.le
        linarith
    · have := nodeVec_curv_pos hr i
      have := mul_nonneg (show 0 ≤ 1 + κ P (.inr i) v by linarith) hk.le
      linarith
  have h1 := mul_pos hs hk
  have h2 := mul_nonneg hu hv
  have h3 := mul_nonneg hu hk.le
  have h4 := mul_nonneg hv hk.le
  norm_num at e
  rcases e with e | e <;> linarith

end

end Triple

/-- Side `s + 1` followed by side `s` is never anticlockwise. -/
lemma not_pos_outer (hr : ∀ i, 0 < (P.disc i).r) (s : Fin 3) (w : Node n) : ¬ Pos P (.inl (s + 1)) (.inl s) w := by
  unfold Pos
  have hc := T.cross_normal_succ s
  have h0 := sin4_pos (T.pos (s + 2)) (T.lt_one (s + 2))
  have e : orth (P.nodeVec (.inl (s + 1))) (P.nodeVec (.inl s)) (P.nodeVec w) 2 = -(cross (T.normal s) (T.normal (s + 1)) * P.nodeVec w 2) / 2 := by
    rw [orth_curv]; simp [nodeVec, ofSide, cross]; ring
  have := mul_nonneg h0.le (nodeVec_curv_nonneg hr w)
  rw [e, hc, not_lt]
  linarith

/-! ### Faces and the inner side -/

/-- Two sets of faces whose boundaries agree up to the direction are equal or complementary. -/
lemma Surface.eq_or_compl {ι : Type*} [Fintype ι] (G : Surface ι) {S S' : ι → ι → Prop} (hS : G.FaceSet S) (hS' : G.FaceSet S')
    (h : ∀ {a b}, G.Adj a b → ((S a b ↔ S' a b) ↔ (S b a ↔ S' b a))) :
    (∀ {a b}, G.Adj a b → (S a b ↔ S' a b)) ∨ ∀ {a b}, G.Adj a b → (S a b ↔ ¬ S' a b) := by
  by_cases hc : ∃ a b, G.Adj a b ∧ (S a b ↔ S' a b)
  · obtain ⟨a, b, hab, h1⟩ := hc
    exact Or.inl fun {c d} hcd => G.conn (fun a b => S a b ↔ S' a b) (fun h1 h2 => by rw [← hS h1, ← hS' h1]; exact h2)
      (fun h1 h2 => (h h1).1 h2) hab h1 hcd
  · push Not at hc
    refine Or.inr fun {a b} hab => ?_
    have := hc a b hab
    tauto

namespace ContactSurface

variable (C : ContactSurface P) {u v w x y z : Node n}

/-- The faces with a node on the inner side of `u → v → w`. -/
def Label (u v w a b : Node n) : Prop := Inner P u v w a ∨ Inner P u v w b ∨ Inner P u v w (C.third a b)

lemma label_third (h : C.Adj x y) : C.Label u v w x y ↔ C.Label u v w y (C.third x y) := by
  unfold Label; rw [C.third_third h]; tauto

variable (hr : ∀ i, 0 < (P.disc i).r)

include hr in
/-- Crossing an edge that is not one of the three does not change the label. -/
lemma label_flip (t : Triple P u v w) (hp : Pos P u v w) (h : C.Adj x y) (hn : (x ≠ u ∧ x ≠ v ∧ x ≠ w) ∨ (y ≠ u ∧ y ≠ v ∧ y ≠ w))
    (hl : C.Label u v w x y) : C.Label u v w y x := by
  have a1 := C.adj_third h
  have a2 := C.adj_third a1
  rw [C.third_third h] at a2
  rcases hn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases hl with hl | hl | hl
    · exact Or.inr (Or.inl hl)
    · exact Or.inl hl
    · exact Or.inr (Or.inl (t.inner_of_adj hr hp (C.adj_iff.1 a2) h1 h2 h3 hl))
  · rcases hl with hl | hl | hl
    · exact Or.inr (Or.inl hl)
    · exact Or.inl hl
    · exact Or.inl (t.inner_of_adj hr hp (C.adj_iff.1 a1).symm h1 h2 h3 hl)

include hr in
/-- **The face on the right of an edge is on the outer side.** -/
lemma third_not_inner (t : Triple P u v w) (hp : Pos P u v w) : ¬ Inner P u v w (C.third v u) := by
  have hvu : C.Adj v u := C.adj_iff.2 t.uv.symm
  by_cases ho : IsOuter v u
  · obtain ⟨s, rfl, rfl⟩ := ho
    rw [C.third_outer]; exact t.side_not_inner hr hp _
  have hd := C.pos hvu ho
  have a1 := C.adj_iff.1 (C.adj_third hvu)
  have a2 := C.adj_third (C.adj_third hvu)
  rw [C.third_third hvu] at a2
  have a2 := C.adj_iff.1 a2
  generalize C.third v u = d at hd a1 a2
  by_cases hdisc : (∃ i, u = .inr i) ∨ ∃ i, v = .inr i
  · intro hin
    have e := orth_edge (P.nodeVec u) (P.nodeVec v) (P.nodeVec w) (P.nodeVec d) (P.nodeVec u + P.nodeVec v)
    have huv := nodeVec_adj' hr t.uv hdisc
    have h1 : ip (P.nodeVec u) (P.nodeVec u + P.nodeVec v) = 0 := by rw [ip_add_right, nodeVec_self hr, huv]; norm_num
    have h2 : ip (P.nodeVec v) (P.nodeVec u + P.nodeVec v) = 0 := by rw [ip_add_right, nodeVec_self hr, ip_comm, huv]; norm_num
    have h3 : ip (P.nodeVec d) (P.nodeVec u + P.nodeVec v) < 0 := by
      rw [ip_add_right]; exact pair_neg hr hdisc a1.ne.symm a2.ne
    have h4 : ip (P.nodeVec w) (P.nodeVec u + P.nodeVec v) < 0 := by
      rw [ip_add_right]; exact pair_neg hr hdisc t.wu.ne t.vw.ne.symm
    have h5 : 0 ≤ (P.nodeVec u + P.nodeVec v) 2 := add_nonneg (nodeVec_curv_nonneg hr u) (nodeVec_curv_nonneg hr v)
    rw [h1, h2, zero_mul, zero_mul, sub_zero, add_zero] at e
    unfold Pos at hp
    rw [orth_swap] at hd
    have h6 := mul_neg_of_neg_of_pos h3 hp
    have h7 := mul_neg_of_neg_of_pos h4 hd
    have h8 := mul_nonneg h5 hin.le
    simp only [Pi.neg_apply] at h7
    linarith
  · -- two sides
    push Not at hdisc
    rcases u with a | i
    swap; · exact absurd rfl (hdisc.1 i)
    rcases v with b | i
    swap; · exact absurd rfl (hdisc.2 i)
    rcases fin3_ne_cases t.uv with rfl | rfl
    · exact absurd ⟨a, rfl, rfl⟩ ho
    · exact absurd hp (not_pos_outer hr b w)

include hr in
/-- **Faces are empty**: no node is on the inner side of a face. -/
lemma face_empty (t : Triple P u v w) (hp : Pos P u v w) (hw : C.third u v = w) (x : Node n) : ¬ Inner P u v w x := by
  intro hx
  have huv : C.Adj u v := C.adj_iff.2 t.uv
  have hvw : C.Adj v w := C.adj_iff.2 t.vw
  have hwu : C.Adj w u := C.adj_iff.2 t.wu
  have hw1 : C.third v w = u := by rw [← hw]; exact C.third_third huv
  have hw2 : C.third w u = v := by rw [← hw1]; exact C.third_third hvw
  have nu : ¬ Inner P u v w u := fun h => (Triple.inner_ne h).1 rfl
  have nv : ¬ Inner P u v w v := fun h => (Triple.inner_ne h).2.1 rfl
  have nw : ¬ Inner P u v w w := fun h => (Triple.inner_ne h).2.2 rfl
  have r1 := C.third_not_inner hr t hp
  have r2 : ¬ Inner P u v w (C.third w v) := fun h => C.third_not_inner hr t.cyc ((pos_cyc _ _ _).2 hp) ((inner_cyc _ _ _ _).2 h)
  have r3 : ¬ Inner P u v w (C.third u w) := fun h =>
    C.third_not_inner hr t.cyc.cyc ((pos_cyc _ _ _).2 ((pos_cyc _ _ _).2 hp)) ((inner_cyc _ _ _ _).2 ((inner_cyc _ _ _ _).2 h))
  obtain ⟨y, hy⟩ := C.exists_adj x
  have hall := C.conn (C.Label u v w) (fun h hl => (C.label_third h).1 hl) (fun {a b} h hl => by
    by_cases hn : (a ≠ u ∧ a ≠ v ∧ a ≠ w) ∨ (b ≠ u ∧ b ≠ v ∧ b ≠ w)
    · exact C.label_flip hr t hp h hn hl
    · have hab := C.ne h
      have ha : a = u ∨ a = v ∨ a = w := by tauto
      have hb : b = u ∨ b = v ∨ b = w := by tauto
      exfalso
      unfold Label at hl
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | exact hab rfl | skip
      · rw [hw] at hl; tauto
      · tauto
      · tauto
      · rw [hw1] at hl; tauto
      · rw [hw2] at hl; tauto
      · tauto) hy (Or.inl hx) huv
  unfold Label at hall
  rw [hw] at hall
  tauto

include hr in
/-- The face on the left of `u → v` is `u → v → w`, or it is on the inner side. -/
lemma third_inner (t : Triple P u v w) (hp : Pos P u v w) (hw : C.third u v ≠ w) : Inner P u v w (C.third u v) := by
  have huv : C.Adj u v := C.adj_iff.2 t.uv
  have ho : ¬ IsOuter u v := by
    rintro ⟨s, rfl, rfl⟩; exact not_pos_outer hr s w hp
  have hd := C.pos huv ho
  have a1 := C.adj_iff.1 (C.adj_third huv)
  have a2 := C.adj_third (C.adj_third huv)
  rw [C.third_third huv] at a2
  have a2 := C.adj_iff.1 a2
  have hemp := fun t' => C.face_empty hr (u := u) (v := v) (w := C.third u v) t' hd rfl w
  generalize C.third u v = d at *
  -- the face contains a disc, because its curvature is not zero
  have hdisc : (∃ i, u = .inr i) ∨ (∃ i, v = .inr i) ∨ ∃ i, d = .inr i := by
    by_contra hcon
    push Not at hcon
    rcases u with a | i
    swap; · exact hcon.1 i rfl
    rcases v with b | i
    swap; · exact hcon.2.1 i rfl
    rcases d with c | i
    swap; · exact hcon.2.2 i rfl
    rw [orth_curv] at hd
    simp [nodeVec, ofSide] at hd
  have t' : Triple P u v d := ⟨t.uv, a1, a2, hdisc⟩
  have hemp := hemp t'
  unfold Inner
  rw [ip_orth_exchange]
  rcases w with s | j
  · -- a side is not on the circle of the face
    refine neg_pos.2 ?_
    refine t'.induct (Q := fun u v d => Pos P u v d → (.inl s : Node n) ≠ u → (.inl s : Node n) ≠ v → (.inl s : Node n) ≠ d →
        ip (P.nodeVec (.inl s)) (orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec d)) < 0)
      (fun h h0 h1 h2 h3 => by rw [← orth_cyc]; exact h ((pos_cyc _ _ _).2 h0) h2 h3 h1) (fun {u v k} t hp h1 h2 h3 => ?_)
      hd t.wu.ne t.vw.ne.symm hw.symm
    have hf := t.factor_pos hr
    have := (t.tri hr).side_neg (t.far hr h1 h2 h3) rfl (nodeVec_curv_nonneg hr _) (nodeVec_curv_nonneg hr _) (nodeVec_curv_pos hr k)
      (mul_pos hf hp)
    rw [ip_smul_right] at this
    exact neg_of_mul_neg_right this hf.le
  · exact neg_pos.2 ((t'.inner_or hr t.wu.ne.symm t.vw.ne hw).resolve_left hemp)

/-- The faces on the inner side of `u → v → w`, with the face `u → v → w` itself. -/
def Inside (u v w a b : Node n) : Prop :=
  C.Label u v w a b ∨ (C.third u v = w ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = u)))

lemma inside_faceSet (t : Triple P u v w) : C.FaceSet (C.Inside u v w) := by
  intro a b h
  have huv : C.Adj u v := C.adj_iff.2 t.uv
  have hvw : C.Adj v w := C.adj_iff.2 t.vw
  have hwu : C.Adj w u := C.adj_iff.2 t.wu
  unfold Inside
  rw [C.label_third h]
  refine or_congr_right (and_congr_right fun hw => ?_)
  have hw1 : C.third v w = u := by rw [← hw]; exact C.third_third huv
  have hw2 : C.third w u = v := by rw [← hw1]; exact C.third_third hvw
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, hw⟩)
    · exact Or.inr (Or.inr ⟨rfl, hw1⟩)
    · exact Or.inl ⟨rfl, hw2⟩
  · have e := C.third_third h
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h2, h1] at e
    · exact Or.inr (Or.inr ⟨by rw [← e, hw], h1⟩)
    · exact Or.inl ⟨by rw [← e, hw1], h1⟩
    · exact Or.inr (Or.inl ⟨by rw [← e, hw2], h1⟩)

lemma inside_cyc (t : Triple P u v w) (a b : Node n) : C.Inside v w u a b ↔ C.Inside u v w a b := by
  have huv : C.Adj u v := C.adj_iff.2 t.uv
  have hvw : C.Adj v w := C.adj_iff.2 t.vw
  have e : C.third v w = u ↔ C.third u v = w := by
    constructor
    · intro h
      have h2 : C.third w u = v := by rw [← h]; exact C.third_third hvw
      rw [← h2]; exact C.third_third (C.adj_iff.2 t.wu)
    · intro h; rw [← h]; exact C.third_third huv
  have e2 : ((a = v ∧ b = w) ∨ (a = w ∧ b = u) ∨ (a = u ∧ b = v)) ↔ ((a = u ∧ b = v) ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = u)) := by
    rw [← or_assoc]; exact or_comm
  unfold Inside Label
  simp only [inner_cyc, e, e2]

include hr in
/-- The inner side is on the left of `u → v`, and not on the right. -/
lemma inside_edge (t : Triple P u v w) (hp : Pos P u v w) : C.Inside u v w u v ∧ ¬ C.Inside u v w v u := by
  have n1 := t.uv.ne
  constructor
  · by_cases hw : C.third u v = w
    · exact Or.inr ⟨hw, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl (Or.inr (Or.inr (C.third_inner hr t hp hw)))
  · rintro ((h | h | h) | ⟨-, ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩⟩)
    · exact (Triple.inner_ne h).2.1 rfl
    · exact (Triple.inner_ne h).1 rfl
    · exact C.third_not_inner hr t hp h
    · exact n1 h.symm
    · exact t.wu.ne h.symm
    · exact t.vw.ne h

include hr in
/-- **The faces on the inner side are bounded by `u → v → w`.** -/
lemma inside_bounds (t : Triple P u v w) (hp : Pos P u v w) {a b : Node n} (h : C.Adj a b) :
    (C.Inside u v w a b ∧ ¬ C.Inside u v w b a) ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = u) := by
  have i1 := C.inside_edge hr t hp
  have i2 := C.inside_edge hr t.cyc ((pos_cyc _ _ _).2 hp)
  have i3 := C.inside_edge hr t.cyc.cyc ((pos_cyc _ _ _).2 ((pos_cyc _ _ _).2 hp))
  rw [C.inside_cyc t, C.inside_cyc t] at i2
  rw [C.inside_cyc t.cyc, C.inside_cyc t.cyc, C.inside_cyc t, C.inside_cyc t] at i3
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hn : (a ≠ u ∧ a ≠ v ∧ a ≠ w) ∨ (b ≠ u ∧ b ≠ v ∧ b ≠ w)
    · rcases h1 with h1 | h1
      · exact absurd (Or.inl (C.label_flip hr t hp h hn h1)) h2
      · exact h1.2
    · have hab := C.ne h
      have ha : a = u ∨ a = v ∨ a = w := by
        by_contra hc; push Not at hc; exact hn (Or.inl hc)
      have hb : b = u ∨ b = v ∨ b = w := by
        by_contra hc; push Not at hc; exact hn (Or.inr hc)
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd h1 i3.2
      · exact absurd h1 i1.2
      · exact absurd rfl hab
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd h1 i2.2
      · exact absurd rfl hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact i1
    · exact i2
    · exact i3

/-- Two sets of faces with the same jump at an edge. -/
lemma same_jump {p q r s : Prop} (h1 : (p ∧ ¬ q) ↔ (r ∧ ¬ s)) (h2 : (q ∧ ¬ p) ↔ (s ∧ ¬ r)) : (p ↔ r) ↔ (q ↔ s) := by
  by_cases p <;> by_cases q <;> by_cases r <;> by_cases s <;> simp_all

/-- Two sets of faces with opposite jumps at an edge. -/
lemma opposite_jump {p q r s : Prop} (h1 : (p ∧ ¬ q) ↔ (s ∧ ¬ r)) (h2 : (q ∧ ¬ p) ↔ (r ∧ ¬ s)) : (p ↔ r) ↔ (q ↔ s) := by
  by_cases p <;> by_cases q <;> by_cases r <;> by_cases s <;> simp_all

include hr in
/-- **The nodes within a region are those on the inner side of its circle.** Here `S` is any set of faces bounded by `u → v → w` that does not contain the outer face. -/
theorem within_iff {S : Node n → Node n → Prop} (hS : C.Region u v w S) (hO : ∀ {a b}, IsOuter a b → ¬ S a b)
    (hd : (∃ i, u = .inr i) ∨ (∃ i, v = .inr i) ∨ ∃ i, w = .inr i) :
    Pos P u v w ∧ ∀ z, C.Within u v w S z ↔ Inner P u v w z := by
  have t : Triple P u v w := ⟨C.adj_iff.1 hS.uv, C.adj_iff.1 hS.vw, C.adj_iff.1 hS.wu, hd⟩
  have n1 := t.uv.ne
  have n2 := t.vw.ne
  have n3 := t.wu.ne
  have huv := (hS.bounds hS.uv).2 (Or.inl ⟨rfl, rfl⟩)
  rcases t.pos_or hr with hp | hp
  · refine ⟨hp, ?_⟩
    have hI := (C.inside_bounds hr t hp hS.uv).2 (Or.inl ⟨rfl, rfl⟩)
    have heq : ∀ {a b}, C.Adj a b → (S a b ↔ C.Inside u v w a b) := by
      refine (C.eq_or_compl hS.faceSet (C.inside_faceSet t) fun {a b} h => ?_).resolve_right fun h => (h hS.uv).1 huv.1 hI.1
      have h1 := hS.bounds h
      have h2 := hS.bounds (C.symm h)
      rw [← C.inside_bounds hr t hp h] at h1
      rw [← C.inside_bounds hr t hp (C.symm h)] at h2
      exact same_jump h1 h2
    intro z
    constructor
    · rintro ⟨h1, h2, h3, y, hy, hz⟩
      rcases (heq hy).1 hz with hl | ⟨-, h⟩
      · have a2 := C.adj_third (C.adj_third hy)
        rw [C.third_third hy] at a2
        rcases hl with hl | hl | hl
        · exact hl
        · exact t.inner_of_adj hr hp (C.adj_iff.1 hy).symm h1 h2 h3 hl
        · exact t.inner_of_adj hr hp (C.adj_iff.1 a2) h1 h2 h3 hl
      · rcases h with h | h | h
        · exact absurd h.1 h1
        · exact absurd h.1 h2
        · exact absurd h.1 h3
    · intro hz
      obtain ⟨h1, h2, h3⟩ := Triple.inner_ne hz
      obtain ⟨y, hy⟩ := C.exists_adj z
      exact ⟨h1, h2, h3, y, hy, (heq hy).2 (Or.inl (Or.inl hz))⟩
  · -- clockwise: then `S` contains the outer face
    exfalso
    have t' := t.swap
    have hcl : ∀ a b, C.Adj a b → (S a b ↔ ¬ C.Inside v u w a b) := by
      have hI := (C.inside_bounds hr t' hp (C.symm hS.uv)).2 (Or.inl ⟨rfl, rfl⟩)
      refine (C.eq_or_compl hS.faceSet (C.inside_faceSet t') fun {a b} h => ?_).elim
        (fun h => absurd ((h hS.uv).1 huv.1) hI.2) fun h a b hab => h hab
      have h1 := hS.bounds h
      have h2 := hS.bounds (C.symm h)
      have h3 := C.inside_bounds hr t' hp h
      have h4 := C.inside_bounds hr t' hp (C.symm h)
      have e : ∀ p q r s t z : Prop, (p ∧ q ∨ r ∧ s ∨ t ∧ z) ↔ (q ∧ p ∨ z ∧ t ∨ s ∧ r) := fun p q r s t z => by
        rw [and_comm (a := q), and_comm (a := z), and_comm (a := s), or_comm (a := t ∧ z)]
      have e1 := e (a = u) (b = v) (a = v) (b = w) (a = w) (b = u)
      have e2 := e (b = u) (a = v) (b = v) (a = w) (b = w) (a = u)
      rw [e1, ← h4] at h1
      rw [e2, ← h3] at h2
      exact opposite_jump h1 h2
    have ho : C.Adj (.inl (0 + 1)) (.inl 0) := C.adj_iff.2 (show (0 + 1 : Fin 3) ≠ 0 by decide)
    have hin := not_not.1 (mt (hcl _ _ ho).2 (hO ⟨0, rfl, rfl⟩))
    have hside := t'.side_not_inner hr hp
    rcases hin with hl | ⟨hw, h⟩
    · unfold Label at hl
      rw [C.third_outer] at hl
      rcases hl with hl | hl | hl <;> exact hside _ hl
    · -- the outer face has no disc
      have ho2 := C.third_outer 0
      have hw1 : C.third u w = v := by rw [← hw]; exact C.third_third (C.symm hS.uv)
      have hw2 : C.third w v = u := by rw [← hw1]; exact C.third_third (C.symm hS.wu)
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at ho2
      · rw [hw] at ho2; rw [← h1, ← h2, ho2] at hd; simp at hd
      · rw [hw1] at ho2; rw [← h1, ← h2, ho2] at hd; simp at hd
      · rw [hw2] at ho2; rw [← h1, ← h2, ho2] at hd; simp at hd

end ContactSurface

end Cores

end Malfatti
