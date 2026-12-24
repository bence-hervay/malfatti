import Modules.Cores.Defs
import Modules.Cores.Dual
import Modules.General.Gasket
import Modules.General.Triangulation

/-!
# The contact graph of an optimal packing is a surface

`ContactSurface P` is a `Surface` on the nodes of `P` whose edges are the contacts. The outer face is the one on the left of `side s + 1 → side s`, and all other faces
`u → v → w` are anticlockwise: the circle `orth u v w` through the contact points has positive curvature.
`Packing.Optimal.exists_contactSurface` constructs it from the frame of `Modules.General.Triangulation`, by adding the outer face.
-/

namespace Malfatti

open Triangle LVec Variational Packing

namespace Cores

variable {T : Triangle} {n : ℕ}

/-- The darts on the left of which the outer face lies. -/
def IsOuter (u v : Node n) : Prop := ∃ s : Fin 3, u = .inl (s + 1) ∧ v = .inl s

/-- The contacts of a packing as a surface. -/
structure ContactSurface (P : Packing T n) extends Surface (Node n) where
  adj_iff : ∀ {u v}, Adj u v ↔ P.Adj u v
  third_outer : ∀ s : Fin 3, third (.inl (s + 1)) (.inl s) = .inl (s + 2)
  /-- All faces but the outer one are anticlockwise. -/
  pos : ∀ {u v}, Adj u v → ¬ IsOuter u v → 0 < orth (P.nodeVec u) (P.nodeVec v) (P.nodeVec (third u v)) 2

/-! ### Orientation -/

/-- An anticlockwise turn around a disc is a positive orientation. -/
lemma orth_pos_of_cross {P : Packing T n} (hr : ∀ i, 0 < (P.disc i).r) {i : Fin n} {v w : Node n}
    (h : 0 < cross (P.dirVec i v) (P.dirVec i w)) : 0 < orth (P.nodeVec (.inr i)) (P.nodeVec v) (P.nodeVec w) 2 := by
  have hi := hr i
  rw [orth_curv]
  rcases v with s | j <;> rcases w with s' | k
  · have e : (P.nodeVec (.inr i) 0 * (P.nodeVec (.inl s) 1 * P.nodeVec (.inl s') 2 - P.nodeVec (.inl s) 2 * P.nodeVec (.inl s') 1)
        - P.nodeVec (.inr i) 1 * (P.nodeVec (.inl s) 0 * P.nodeVec (.inl s') 2 - P.nodeVec (.inl s) 2 * P.nodeVec (.inl s') 0)
        + P.nodeVec (.inr i) 2 * (P.nodeVec (.inl s) 0 * P.nodeVec (.inl s') 1 - P.nodeVec (.inl s) 1 * P.nodeVec (.inl s') 0)) / 2
        = cross (P.dirVec i (.inl s)) (P.dirVec i (.inl s')) / (2 * (P.disc i).r) := by
      simp [nodeVec, ofDisc, ofSide, cross, dirVec]; field_simp
    rw [e]; positivity
  · have hk := hr k
    have e : (P.nodeVec (.inr i) 0 * (P.nodeVec (.inl s) 1 * P.nodeVec (.inr k) 2 - P.nodeVec (.inl s) 2 * P.nodeVec (.inr k) 1)
        - P.nodeVec (.inr i) 1 * (P.nodeVec (.inl s) 0 * P.nodeVec (.inr k) 2 - P.nodeVec (.inl s) 2 * P.nodeVec (.inr k) 0)
        + P.nodeVec (.inr i) 2 * (P.nodeVec (.inl s) 0 * P.nodeVec (.inr k) 1 - P.nodeVec (.inl s) 1 * P.nodeVec (.inr k) 0)) / 2
        = cross (P.dirVec i (.inl s)) (P.dirVec i (.inr k)) / (2 * (P.disc i).r * (P.disc k).r) := by
      simp [nodeVec, ofDisc, ofSide, cross, dirVec]; field_simp; ring
    rw [e]; positivity
  · have hj := hr j
    have e : (P.nodeVec (.inr i) 0 * (P.nodeVec (.inr j) 1 * P.nodeVec (.inl s') 2 - P.nodeVec (.inr j) 2 * P.nodeVec (.inl s') 1)
        - P.nodeVec (.inr i) 1 * (P.nodeVec (.inr j) 0 * P.nodeVec (.inl s') 2 - P.nodeVec (.inr j) 2 * P.nodeVec (.inl s') 0)
        + P.nodeVec (.inr i) 2 * (P.nodeVec (.inr j) 0 * P.nodeVec (.inl s') 1 - P.nodeVec (.inr j) 1 * P.nodeVec (.inl s') 0)) / 2
        = cross (P.dirVec i (.inr j)) (P.dirVec i (.inl s')) / (2 * (P.disc i).r * (P.disc j).r) := by
      simp [nodeVec, ofDisc, ofSide, cross, dirVec]; field_simp; ring
    rw [e]; positivity
  · have hj := hr j
    have hk := hr k
    have e : (P.nodeVec (.inr i) 0 * (P.nodeVec (.inr j) 1 * P.nodeVec (.inr k) 2 - P.nodeVec (.inr j) 2 * P.nodeVec (.inr k) 1)
        - P.nodeVec (.inr i) 1 * (P.nodeVec (.inr j) 0 * P.nodeVec (.inr k) 2 - P.nodeVec (.inr j) 2 * P.nodeVec (.inr k) 0)
        + P.nodeVec (.inr i) 2 * (P.nodeVec (.inr j) 0 * P.nodeVec (.inr k) 1 - P.nodeVec (.inr j) 1 * P.nodeVec (.inr k) 0)) / 2
        = cross (P.dirVec i (.inr j)) (P.dirVec i (.inr k)) / (2 * (P.disc i).r * (P.disc j).r * (P.disc k).r) := by
      simp [nodeVec, ofDisc, cross, dirVec]; field_simp; ring
    rw [e]; positivity

/-! ### The faces -/

section Faces

variable {P : Packing T n} (F : Frame P) (hP : P.Optimal)

include hP in
/-- Faces around a disc turn anticlockwise. -/
lemma face_turn {i : Fin n} {v w : Node n} (h : F.Face (.inr i) v w) : 0 < cross (P.dirVec i v) (P.dirVec i w) := by
  obtain ⟨e, f, hn, rfl, rfl⟩ := h
  obtain ⟨k, -, g0, g1⟩ := F.next_gap hP hn
  obtain ⟨he, hf⟩ := F.next_ends hn
  exact (F.ang_eq (F.other_spec he).1 (F.other_spec hf).1 rfl g0 g1).2

include hP in
/-- Every contact has a face on its left, but the outer face is missing. -/
lemma exists_face {u v : Node n} (h : P.Adj u v) (ho : ¬ IsOuter u v) : ∃ w, F.Face u v w := by
  rcases u with s | i
  · rcases v with s' | j
    · rcases fin3_ne_cases h with rfl | rfl
      · exact Frame.Face.exists_side F s
      · exact absurd ⟨s', rfl, rfl⟩ ho
    · obtain ⟨w, hw⟩ := Frame.Face.exists_prev F hP h.symm
      exact ⟨w, Frame.Face.cyc F hP (Frame.Face.cyc F hP hw)⟩
  · exact Frame.Face.exists_next F hP h

open Classical in
/-- The third node of the face on the left. -/
noncomputable def thirdNode (u v : Node n) : Node n :=
  if h : ∃ w, F.Face u v w then h.choose else match u, v with
    | .inl s, .inl s' => .inl (-(s + s'))
    | _, _ => u

lemma thirdNode_eq {u v w : Node n} (h : F.Face u v w) : thirdNode F u v = w := by
  have h' : ∃ w, F.Face u v w := ⟨w, h⟩
  rw [thirdNode, dite_eq_left h']
  exact Frame.Face.unique F h'.choose_spec h

lemma thirdNode_outer (s : Fin 3) : thirdNode F (.inl (s + 1)) (.inl s) = .inl (s + 2) := by
  have h' : ¬ ∃ w, F.Face (.inl (s + 1)) (.inl s) w := fun ⟨w, h⟩ => Frame.Face.no_outer F s w h
  rw [thirdNode, dite_eq_right h']
  exact congrArg Sum.inl ((show ∀ s : Fin 3, -(s + 1 + s) = s + 2 by decide) s)

include hP in
lemma face_thirdNode {u v : Node n} (h : P.Adj u v) (ho : ¬ IsOuter u v) : F.Face u v (thirdNode F u v) := by
  obtain ⟨w, hw⟩ := exists_face F hP h ho
  rwa [thirdNode_eq F hw]

include hP in
lemma adj_thirdNode {u v : Node n} (h : P.Adj u v) : P.Adj v (thirdNode F u v) := by
  by_cases ho : IsOuter u v
  · obtain ⟨s, rfl, rfl⟩ := ho
    rw [thirdNode_outer]
    exact (show ∀ s : Fin 3, s ≠ s + 2 by decide) s
  · exact (Frame.Face.adj F (Frame.Face.cyc F hP (face_thirdNode F hP h ho))).1

include hP in
lemma thirdNode_thirdNode {u v : Node n} (h : P.Adj u v) : thirdNode F v (thirdNode F u v) = u := by
  by_cases ho : IsOuter u v
  · obtain ⟨s, rfl, rfl⟩ := ho
    rw [thirdNode_outer]
    have := thirdNode_outer F (s + 2)
    rwa [fin3_add_two_add_one, fin3_add_two_add_two] at this
  · exact thirdNode_eq F (Frame.Face.cyc F hP (face_thirdNode F hP h ho))

include hP in
/-- A set of darts that is closed under going around a face and crossing an edge, and contains a side, contains all darts. -/
lemma all_of_side {S : Node n → Node n → Prop} (h3 : ∀ {u v}, P.Adj u v → S u v → S v (thirdNode F u v))
    (h2 : ∀ {u v}, P.Adj u v → S u v → S v u) (h0 : S (.inl 0) (.inl 1)) {a b : Node n} (hab : P.Adj a b) : S a b := by
  have adj : ∀ {s s' : Fin 3}, s ≠ s' → P.Adj (.inl s) (.inl s') := fun h => h
  have o1 : S (.inl 1) (.inl 0) := h2 (adj (by decide)) h0
  have o2 : S (.inl 0) (.inl 2) := by have := h3 (adj (by decide)) o1; rwa [show (1 : Fin 3) = 0 + 1 from rfl, thirdNode_outer] at this
  have o3 : S (.inl 2) (.inl 1) := by have := h3 (adj (by decide)) o2; rwa [show (0 : Fin 3) = 2 + 1 from rfl, thirdNode_outer] at this
  have hside : ∀ s : Fin 3, S (.inl s) (.inl (s + 1)) := by
    intro s; fin_cases s
    · exact h0
    · exact h2 (adj (by decide)) o3
    · exact h2 (adj (by decide)) o2
  have hreach := Frame.Face.connected F hP (fun u v => P.Adj u v ∧ S u v) (fun h => h.1) (fun s => ⟨by
      show s ≠ s + 1
      revert s; decide, hside s⟩)
    (fun {u v w} h hF => by
      have e1 := thirdNode_eq F hF
      have hF' := Frame.Face.cyc F hP hF
      have e2 := thirdNode_eq F hF'
      have a1 := (Frame.Face.adj F hF').1
      have s1 : S v w := by have := h3 h.1 h.2; rwa [e1] at this
      exact ⟨⟨a1, s1⟩, (Frame.Face.adj F (Frame.Face.cyc F hP hF')).1, by have := h3 a1 s1; rwa [e2] at this⟩)
    (fun h _ => ⟨h.1.symm, h2 h.1 h.2⟩)
  have hdisc : ∀ {i v}, P.Adj (.inr i) v → S (.inr i) v := fun {i v} hv => by
    obtain ⟨w, hw1, hw2⟩ := hreach i
    refine Frame.Face.all_of_closed F hP i (fun v => S (.inr i) v) ⟨w, hw1.symm, h2 hw1 hw2⟩ (fun {v w} hv hF => ?_) hv
    have e1 := thirdNode_eq F hF
    have hF' := Frame.Face.cyc F hP hF
    have e2 := thirdNode_eq F hF'
    have s1 : S v w := by have := h3 (Frame.Face.adj F hF).1 hv; rwa [e1] at this
    have s2 := h3 (Frame.Face.adj F hF').1 s1
    rw [e2] at s2
    exact h2 (Frame.Face.adj F hF).2.symm s2
  rcases a with s | i
  · rcases b with s' | j
    · rcases fin3_ne_cases hab with rfl | rfl
      · exact hside s
      · exact h2 (adj (Ne.symm hab)) (hside s')
    · exact h2 hab.symm (hdisc hab.symm)
  · exact hdisc hab

include hP in
/-- If there is a disc, the three sides are not a face, except from outside. -/
lemma face_has_disc (i₀ : Fin n) {u v w : Node n} (h : F.Face u v w) :
    (∃ i, u = .inr i) ∨ (∃ i, v = .inr i) ∨ ∃ i, w = .inr i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hu, hv, hw⟩ := hcon
  rcases u with a | i
  swap; · exact hu i rfl
  rcases v with b | i
  swap; · exact hv i rfl
  rcases w with c | i
  swap; · exact hw i rfl
  have next : ∀ {a b c : Fin 3}, F.Face (.inl a) (.inl b) (.inl c) → b = a + 1 := fun {a b c} h => by
    rcases fin3_ne_cases (Frame.Face.adj F h).1 with e | e
    · exact e
    · subst e; exact absurd h (Frame.Face.no_outer F b _)
  have h' := Frame.Face.cyc F hP h
  have h'' := Frame.Face.cyc F hP h'
  obtain rfl := next h
  obtain rfl := next h'
  have hall : ∀ s : Fin 3, F.Face (.inl s) (.inl (s + 1)) (.inl (s + 1 + 1)) := by
    have : ∀ a s : Fin 3, s = a ∨ s = a + 1 ∨ s = a + 1 + 1 := by decide
    intro s
    rcases this a s with rfl | rfl | rfl
    · exact h
    · rwa [show ∀ a : Fin 3, a + 1 + 1 + 1 = a by decide]
    · rwa [show ∀ a : Fin 3, a + 1 + 1 + 1 = a by decide]
  obtain ⟨v, s, -, hs⟩ := Frame.Face.connected F hP (fun u v => ∃ s : Fin 3, u = .inl s ∧ v = .inl (s + 1))
    (by rintro _ _ ⟨s, rfl, rfl⟩; exact (Frame.Face.adj F (hall s)).1) (fun s => ⟨s, rfl, rfl⟩)
    (by
      rintro _ _ w ⟨s, rfl, rfl⟩ hF
      obtain rfl := Frame.Face.unique F hF (hall s)
      exact ⟨⟨s + 1, rfl, rfl⟩, s + 1 + 1, rfl, by rw [show ∀ a : Fin 3, a + 1 + 1 + 1 = a by decide]⟩)
    (fun h hs => absurd h (by push Not; exact fun s h1 h2 => hs s ⟨h1, h2⟩)) i₀
  exact absurd hs (by simp)

end Faces

/-- **The contacts of an optimal packing with positive radii form a surface.** -/
theorem _root_.Malfatti.Packing.Optimal.exists_contactSurface {P : Packing T n} (hP : P.Optimal) (hr : ∀ i, 0 < (P.disc i).r)
    (i₀ : Fin n) : Nonempty (ContactSurface P) := by
  obtain ⟨F⟩ := Frame.exists P hr
  exact ⟨{
    Adj := P.Adj
    third := thirdNode F
    symm := Adj.symm
    ne := Adj.ne
    adj_third := adj_thirdNode F hP
    third_third := thirdNode_thirdNode F hP
    conn := fun S h3 h2 {u v a b} huv hS hab => by
      by_cases h0 : S (.inl 0) (.inl 1)
      · exact all_of_side F hP h3 h2 h0 hab
      · -- otherwise the complement of `S` is everything
        refine absurd hS (all_of_side F hP (S := fun u v => ¬ S u v) (fun {u v} h hn hS => hn ?_) (fun h hn hS => hn (h2 h.symm hS)) h0 huv)
        have a1 := adj_thirdNode F hP h
        have a2 := adj_thirdNode F hP a1
        have s1 := h3 a1 hS
        rw [thirdNode_thirdNode F hP h] at a2 s1
        have s2 := h3 a2 s1
        have e := thirdNode_thirdNode F hP a1
        rw [thirdNode_thirdNode F hP h] at e
        rwa [e] at s2
    exists_adj := by
      rintro (s | i)
      · exact ⟨.inl (s + 1), by show s ≠ s + 1; revert s; decide⟩
      · obtain ⟨v, hv⟩ := Frame.Face.connected F hP P.Adj id (fun s => by show s ≠ s + 1; revert s; decide)
          (fun h hF => ⟨(Frame.Face.adj F (Frame.Face.cyc F hP hF)).1, (Frame.Face.adj F hF).2.symm⟩) (fun h _ => h.symm) i
        exact ⟨v, hv.symm⟩
    euler := fun D hD => by
      have := Frame.Face.card_le F hP D hD
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    adj_iff := Iff.rfl
    third_outer := thirdNode_outer F
    pos := fun {u v} h ho => by
      have hF := face_thirdNode F hP h ho
      generalize thirdNode F u v = w at hF
      rcases face_has_disc F hP i₀ hF with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact orth_pos_of_cross hr (face_turn F hP hF)
      · rw [← orth_cyc]
        exact orth_pos_of_cross hr (face_turn F hP (Frame.Face.cyc F hP hF))
      · rw [← orth_cyc, ← orth_cyc]
        exact orth_pos_of_cross hr (face_turn F hP (Frame.Face.cyc F hP (Frame.Face.cyc F hP hF))) }⟩

end Cores

end Malfatti
