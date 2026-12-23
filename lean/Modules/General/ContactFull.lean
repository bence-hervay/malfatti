import Modules.General.ContactDrawing
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sets

/-!
# The contact drawing of an optimal packing is full

`Frame.drawing` is the drawing of the contact graph with the three sides joined to each other. For an optimal
packing with positive radii it is `Drawing.Full`: every disc has a contact to its left and to its right
(`Optimal.locked_dir`), there are at least `3 n + 3` edges (`Optimal.three_mul_le_contacts`), and only the `n` discs
and the lower right side can see an edge above or below them.
-/

namespace Malfatti

open Triangle Variational

namespace Packing

variable {T : Triangle} {n : ℕ} {P : Packing T n}

namespace Frame

variable (F : Frame P)

lemma nx_injective : Function.Injective F.nx := by
  have hM := F.M_pos
  have key : ∀ s i, F.nx (.inl s) ≠ F.nx (.inr i) := by
    intro s i
    have := F.ctr_lt i
    rcases F.side_cases s with rfl | rfl | rfl
    · rw [nx_b]; simp only [nx]; linarith [this.1]
    · rw [nx_b1]; simp only [nx]; linarith [this.2]
    · rw [nx_b2]; simp only [nx]; linarith [this.2]
  rintro (s | i) (s' | j) h
  · rcases F.side_cases s with rfl | rfl | rfl <;> rcases F.side_cases s' with rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [nx_b, nx_b1, nx_b2] at h; linarith)
  · exact absurd h (key _ _)
  · exact absurd h.symm (key _ _)
  · by_contra hne
    exact F.ctr_ne i j (fun e => hne (by rw [e])) h

/-- The edges of the drawing: adjacent nodes, ordered by abscissa. -/
abbrev Edge : Type := {e : Node n × Node n // F.nx e.1 < F.nx e.2 ∧ P.Adj e.1 e.2}

/-- Height of an edge: a contact curve, the roof or the floor. -/
noncomputable def hgt : Node n → Node n → ℝ → ℝ
  | .inr i, q, s => F.line i q s
  | .inl k, .inr j, s => F.line j (.inl k) s
  | .inl k, .inl k', _ => if k = F.b ∧ k' = F.b + 2 then F.K else -F.K

/-- An edge that is a contact: disc `i` and node `q`, in one of the two orders. -/
def IsContact (v w : Node n) (i : Fin n) (q : Node n) : Prop :=
  P.Adj (.inr i) q ∧ (∀ s, F.hgt v w s = F.line i q s) ∧ ((v = .inr i ∧ w = q) ∨ (v = q ∧ w = .inr i))

lemma edge_cases {v w : Node n} (h : F.nx v < F.nx w) (ha : P.Adj v w) :
    (∃ i q, F.IsContact v w i q) ∨
    (v = .inl F.b ∧ w = .inl (F.b + 2) ∧ ∀ s, F.hgt v w s = F.K) ∨
    (v = .inl F.b ∧ w = .inl (F.b + 1) ∧ ∀ s, F.hgt v w s = -F.K) ∨
    (v = .inl (F.b + 1) ∧ w = .inl (F.b + 2) ∧ ∀ s, F.hgt v w s = -F.K) := by
  have hM := F.M_pos
  rcases v with k | i
  · rcases w with k' | j
    · right
      have h12 : F.b + 1 ≠ F.b + 2 := by generalize F.b = b; revert b; decide
      have h01 : F.b + 1 ≠ F.b := by generalize F.b = b; revert b; decide
      rcases F.side_cases k with rfl | rfl | rfl <;> rcases F.side_cases k' with rfl | rfl | rfl <;>
        simp only [nx_b, nx_b1, nx_b2] at h <;>
        first
        | (exfalso; linarith)
        | exact Or.inl ⟨rfl, rfl, fun s => by simp [hgt]⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl, fun s => by simp [hgt, h12]⟩)
        | exact Or.inr (Or.inr ⟨rfl, rfl, fun s => by simp [hgt, h01]⟩)
    · exact Or.inl ⟨j, .inl k, ha.symm, fun s => rfl, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨i, w, ha, fun s => rfl, Or.inl ⟨rfl, rfl⟩⟩

variable {F}

lemma IsContact.span {v w : Node n} {i : Fin n} {q : Node n} (h : F.IsContact v w i q) {s : ℝ}
    (h1 : F.nx v < s) (h2 : s < F.nx w) :
    (F.nx (.inr i) < s ∧ s < F.nx q) ∨ (F.nx q < s ∧ s < F.nx (.inr i)) := by
  rcases h.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

lemma IsContact.bound {v w : Node n} {i : Fin n} {q : Node n} (h : F.IsContact v w i q) {s : ℝ}
    (h1 : F.nx v ≤ s) (h2 : s ≤ F.nx w) : -F.K < F.hgt v w s ∧ F.hgt v w s < F.K := by
  rw [h.2.1]
  exact F.line_bound i q ((F.nx_range v).1.trans h1) (h2.trans (F.nx_range w).2)

variable (F)

/-- **Two edges never meet** over a common point of their open spans. -/
lemma hgt_ne {v w v' w' : Node n} (h : F.nx v < F.nx w) (ha : P.Adj v w) (h' : F.nx v' < F.nx w')
    (ha' : P.Adj v' w') (hne : ¬ (v = v' ∧ w = w')) {s : ℝ} (h1 : F.nx v < s) (h2 : s < F.nx w)
    (h3 : F.nx v' < s) (h4 : s < F.nx w') : F.hgt v w s ≠ F.hgt v' w' s := by
  have hK := F.K_pos
  have hM := F.M_pos
  intro heq
  rcases F.edge_cases h ha with ⟨i, q, c⟩ | c <;> rcases F.edge_cases h' ha' with ⟨j, q', c'⟩ | c'
  · -- two contact curves
    have g1 := F.gauge_line c.1 (c.span h1 h2)
    have g2 := F.gauge_line c'.1 (c'.span h3 h4)
    rw [c.2.1, c'.2.1] at heq
    rw [← heq] at g2
    have d1 : ∀ {k : Fin n}, F.nx (.inr k) < s ∨ s < F.nx (.inr k) →
        0 < P.cdist k (F.pt s (F.line i q s)) := fun hk =>
      F.cdist_pos (by rcases hk with hk | hk <;> [exact hk.ne'; exact hk.ne])
    have := gauge_cross F.r_pos c.1.ne.symm c'.1.ne.symm
      (d1 ((c.span h1 h2).imp And.left And.right)) (d1 ((c'.span h3 h4).imp And.left And.right))
      (fun k hk => d1 (by
        rcases c.span h1 h2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact Or.inr (hk ▸ h)
        · exact Or.inl (hk ▸ h))) g1 g2
    apply hne
    rcases c.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases c'.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact absurd h h'.asymm
  · have b1 := c.bound h1.le h2.le
    rcases c' with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [heq, e] at b1 <;> linarith [b1.1, b1.2]
  · have b1 := c'.bound h3.le h4.le
    rcases c with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [← heq, e] at b1 <;> linarith [b1.1, b1.2]
  · rcases c with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases c' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
      first
      | exact hne ⟨rfl, rfl⟩
      | (rw [e, e'] at heq; linarith)

/-- All edges are graphs of affine functions. -/
lemma hgt_affine {v w : Node n} (h : F.nx v < F.nx w) (ha : P.Adj v w) :
    ∃ α β, ∀ s, F.hgt v w s = α + β * s := by
  rcases F.edge_cases h ha with ⟨i, q, c⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
  · exact ⟨cross F.d (P.ctr i) - F.slope i q * dot F.d (P.ctr i), F.slope i q, fun s => by
      rw [c.2.1]; simp only [line]; ring⟩
  · exact ⟨F.K, 0, fun s => by rw [e]; ring⟩
  · exact ⟨-F.K, 0, fun s => by rw [e]; ring⟩
  · exact ⟨-F.K, 0, fun s => by rw [e]; ring⟩

/-- No node lies on an edge. -/
lemma hgt_off {v w u : Node n} (h : F.nx v < F.nx w) (ha : P.Adj v w) (h1 : F.nx v < F.nx u)
    (h2 : F.nx u < F.nx w) : F.hgt v w (F.nx u) ≠ F.ny u := by
  have hK := F.K_pos
  have hM := F.M_pos
  intro heq
  rcases u with k | k
  · -- a side: only `b + 1` is passed by edges, and it lies on the floor
    simp only [ny] at heq
    rcases F.edge_cases h ha with ⟨i, q, c⟩ | c
    · have := c.bound h1.le h2.le; rw [heq] at this; exact lt_irrefl _ this.1
    · rcases c with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
      · rw [e] at heq; linarith
      · rcases F.side_cases k with rfl | rfl | rfl <;> simp only [nx_b, nx_b1, nx_b2] at h1 h2 <;> linarith
      · rcases F.side_cases k with rfl | rfl | rfl <;> simp only [nx_b, nx_b1, nx_b2] at h1 h2 <;> linarith
  · rcases F.edge_cases h ha with ⟨i, q, c⟩ | c
    · -- a centre on a contact curve has negative gauge
      have g := F.gauge_line c.1 (c.span h1 h2)
      rw [← c.2.1, heq, F.pt_ctr] at g
      have hki : (Sum.inr i : Node n) ≠ .inr k := by
        rintro e
        rcases c.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [e] at h1; exact lt_irrefl _ h1
        · rw [e] at h2; exact lt_irrefl _ h2
      have hkq : q ≠ .inr k := by
        rintro e
        rcases c.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [e] at h2; exact lt_irrefl _ h2
        · rw [e] at h1; exact lt_irrefl _ h1
      have a1 := P.gauge_add_nonneg hki (P.ctr k)
      have a2 := P.gauge_add_nonneg hkq (P.ctr k)
      have a3 : P.gauge (.inr k) (P.ctr k) = -(P.disc k).r := by
        simp [gauge, cdist, ctr, Disc.centre]
      have := F.r_pos k
      linarith
    · have b1 := F.ctr_bound k
      rcases c with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [← heq, e] at b1 <;> linarith [b1.1, b1.2]

/-- An edge starts at its left end, except at the leftmost node. -/
lemma hgt_left {v w u : Node n} (h : F.nx v < F.nx w) (ha : P.Adj v w) (hu : F.nx u < F.nx v) :
    F.hgt v w (F.nx v) = F.ny v := by
  have hM := F.M_pos
  rcases v with k | i
  · rcases F.edge_cases h ha with ⟨i, q, c⟩ | c
    · -- a contact to a side on its left: the side is `b`, the leftmost node
      exfalso
      rcases c.2.2 with ⟨hv, -⟩ | ⟨hv, rfl⟩
      · exact absurd hv (by simp)
      · have hi := F.ctr_lt i
        have hr := (F.nx_range u).1
        rcases F.side_cases k with rfl | rfl | rfl <;> simp only [nx_b, nx_b1, nx_b2] at h hu <;>
          simp only [nx] at h <;> linarith [hi.1, hi.2]
    · have hr := (F.nx_range u).1
      rcases c with ⟨hv, -, e⟩ | ⟨hv, -, e⟩ | ⟨hv, -, e⟩
      · rw [hv, nx_b] at hu; linarith
      · rw [hv, nx_b] at hu; linarith
      · rw [e]; rfl
  · exact F.line_self i w

/-- An edge ends at its right end, if this is a disc or if the edge is part of the floor. -/
lemma hgt_right {v w : Node n} (h : F.nx v < F.nx w) (ha : P.Adj v w)
    (hw : (∃ i, w = .inr i) ∨ (v = .inl F.b ∧ w = .inl (F.b + 1))) : F.hgt v w (F.nx w) = F.ny w := by
  rcases hw with ⟨j, rfl⟩ | ⟨rfl, rfl⟩
  · rcases v with k | i
    · exact F.line_self j (.inl k)
    · exact F.line_disc ha.1
  · have h12 : F.b + 1 ≠ F.b + 2 := by generalize F.b = b; revert b; decide
    simp [hgt, ny, h12]

/-- The sign of the difference of two edges does not change between two points where they do not meet. -/
lemma sign_const {v w v' w' : Node n} (h : F.nx v < F.nx w) (ha : P.Adj v w) (h' : F.nx v' < F.nx w')
    (ha' : P.Adj v' w') {s t : ℝ} (hs : F.hgt v w s ≠ F.hgt v' w' s) (ht : F.hgt v w t ≠ F.hgt v' w' t)
    (hb : ∀ u, min s t < u → u < max s t → F.hgt v w u ≠ F.hgt v' w' u) :
    F.hgt v w s < F.hgt v' w' s ↔ F.hgt v w t < F.hgt v' w' t := by
  obtain ⟨α, β, e⟩ := F.hgt_affine h ha
  obtain ⟨α', β', e'⟩ := F.hgt_affine h' ha'
  have haff : ∃ a c, ∀ s, F.hgt v' w' s - F.hgt v w s = a + c * s :=
    ⟨α' - α, β' - β, fun s => by rw [e, e']; ring⟩
  have key : ∀ {s t}, F.hgt v w s ≠ F.hgt v' w' s →
      (∀ u, min s t < u → u < max s t → F.hgt v w u ≠ F.hgt v' w' u) →
      F.hgt v w t < F.hgt v' w' t → F.hgt v w s < F.hgt v' w' s := by
    intro s t hs hb hlt
    by_contra hc
    have hgt : F.hgt v' w' s < F.hgt v w s := lt_of_le_of_ne (not_lt.1 hc) hs.symm
    have hst : s ≠ t := by rintro rfl; exact hc hlt
    obtain ⟨u, u1, u2, u3⟩ := affine_zero haff hst (sub_neg.2 hgt) (sub_pos.2 hlt)
    exact hb u u1 u2 (sub_eq_zero.1 u3).symm
  exact ⟨key ht (by rwa [min_comm, max_comm]), key hs hb⟩

/-- **The contact graph of the packing as a drawing.** -/
noncomputable def drawing : Drawing (Node n) F.Edge where
  x := F.nx
  y := F.ny
  l e := e.1.1
  r e := e.1.2
  h e := F.hgt e.1.1 e.1.2
  x_inj := F.nx_injective
  x_lt e := e.2.1
  ext e f h1 h2 := Subtype.ext (Prod.ext h1 h2)
  order e f hne := by
    have hne' : ¬ (e.1.1 = f.1.1 ∧ e.1.2 = f.1.2) := fun h => hne (Subtype.ext (Prod.ext h.1 h.2))
    have hn := fun {s} => F.hgt_ne e.2.1 e.2.2 f.2.1 f.2.2 hne' (s := s)
    by_cases hc : ∃ s, F.nx e.1.1 < s ∧ s < F.nx e.1.2 ∧ F.nx f.1.1 < s ∧ s < F.nx f.1.2 ∧
        F.hgt e.1.1 e.1.2 s < F.hgt f.1.1 f.1.2 s
    · obtain ⟨t, t1, t2, t3, t4, ht⟩ := hc
      refine Or.inl fun s s1 s2 s3 s4 => ?_
      refine (F.sign_const e.2.1 e.2.2 f.2.1 f.2.2 (hn s1 s2 s3 s4) (hn t1 t2 t3 t4) fun u u1 u2 => ?_).2 ht
      exact hn ((lt_min s1 t1).trans u1) (u2.trans (max_lt s2 t2)) ((lt_min s3 t3).trans u1)
        (u2.trans (max_lt s4 t4))
    · refine Or.inr fun s s1 s2 s3 s4 => ?_
      exact lt_of_le_of_ne (not_lt.1 fun h => hc ⟨s, s1, s2, s3, s4, h⟩) (hn s1 s2 s3 s4).symm
  off e v h1 h2 := F.hgt_off e.2.1 e.2.2 h1 h2
  left_end e f h1 h2 s s1 s2 s3 := by
    have hne' : ¬ (e.1.1 = f.1.1 ∧ e.1.2 = f.1.2) := fun h => by rw [h.1] at h1; exact lt_irrefl _ h1
    have e0 := F.hgt_left e.2.1 e.2.2 h1
    have ho := F.hgt_off f.2.1 f.2.2 h1 h2
    rw [← e0] at ho ⊢
    refine F.sign_const e.2.1 e.2.2 f.2.1 f.2.2 (F.hgt_ne e.2.1 e.2.2 f.2.1 f.2.2 hne' s1 s2 (h1.trans s1) s3)
      ho.symm fun u u1 u2 => ?_
    rw [min_eq_right s1.le] at u1; rw [max_eq_left s1.le] at u2
    exact F.hgt_ne e.2.1 e.2.2 f.2.1 f.2.2 hne' u1 (u2.trans s2) (h1.trans u1) (u2.trans s3)
  right_end e f h1 h2 s s1 s2 s3 := by
    have hM := F.M_pos
    have hK := F.K_pos
    have hne' : ¬ (e.1.1 = f.1.1 ∧ e.1.2 = f.1.2) := fun h => by rw [h.2] at h2; exact lt_irrefl _ h2
    have hbet : ∀ u, min s (F.nx e.1.2) < u → u < max s (F.nx e.1.2) →
        F.hgt e.1.1 e.1.2 u ≠ F.hgt f.1.1 f.1.2 u := by
      intro u u1 u2
      rw [min_eq_left s2.le] at u1; rw [max_eq_right s2.le] at u2
      exact F.hgt_ne e.2.1 e.2.2 f.2.1 f.2.2 hne' (s1.trans u1) u2 (s3.trans u1) (u2.trans h2)
    have hs := F.hgt_ne e.2.1 e.2.2 f.2.1 f.2.2 hne' s1 s2 s3 (s2.trans h2)
    have ho := F.hgt_off f.2.1 f.2.2 h1 h2
    by_cases hw : (∃ i, e.1.2 = .inr i) ∨ (e.1.1 = .inl F.b ∧ e.1.2 = .inl (F.b + 1))
    · have e0 := F.hgt_right e.2.1 e.2.2 hw
      rw [← e0] at ho ⊢
      exact F.sign_const e.2.1 e.2.2 f.2.1 f.2.2 hs ho.symm hbet
    · -- `e` is a ray to side `b + 1`, and `f` passes above that node
      have hyl : F.ny e.1.2 < F.hgt f.1.1 f.1.2 (F.nx e.1.2) ∧
          F.hgt e.1.1 e.1.2 (F.nx e.1.2) < F.hgt f.1.1 f.1.2 (F.nx e.1.2) := by
        push Not at hw
        obtain ⟨hw1, hw2⟩ := hw
        rcases F.edge_cases e.2.1 e.2.2 with ⟨i, q, c⟩ | ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩
        · have hvi : e.1.1 = .inr i ∧ e.1.2 = q := by
            rcases c.2.2 with h | h
            · exact h
            · exact absurd h.2 (hw1 i)
          rcases q with k | j
          swap
          · exact absurd hvi.2 (hw1 j)
          have hi := F.ctr_lt i
          have h5 := e.2.1
          rw [hvi.1, hvi.2] at h5
          rw [hvi.2] at h1 h2 ⊢
          have hr2 := (F.nx_range f.1.2).2
          rcases F.side_cases k with rfl | rfl | rfl
          · rw [nx_b] at h5; simp only [nx] at h5; linarith [hi.1]
          · -- the ray to `b + 1` against a ray to `b + 2` or the roof
            rw [nx_b1] at h1 h2 ⊢
            have b1 := c.bound (s := F.M) (by rw [hvi.1]; simp only [nx]; exact hi.2.le)
              (by rw [hvi.2, nx_b1])
            have c2 := c.2.1
            simp only [hvi.2] at b1 c2
            rcases F.edge_cases f.2.1 f.2.2 with ⟨j, q', c'⟩ | ⟨h6, h7, e7⟩ | ⟨h6, h7, -⟩ | ⟨h6, h7, -⟩
            · have hj := F.ctr_lt j
              have b2 := c'.bound h1.le h2.le
              refine ⟨by simpa [ny] using b2.1, ?_⟩
              rcases c'.2.2 with ⟨h8, h9⟩ | ⟨h8, h9⟩
              · rw [h9] at h2
                rcases q' with k' | j'
                · rcases F.side_cases k' with rfl | rfl | rfl
                  · rw [nx_b] at h2; linarith
                  · rw [nx_b1] at h2; exact absurd h2 (lt_irrefl _)
                  · rw [c2, c'.2.1]
                    exact F.sides_lt i j
                · have := F.ctr_lt j'; simp only [nx] at h2; linarith [this.2]
              · rw [h9] at h2; simp only [nx] at h2; linarith [hj.2]
            · rw [e7]; simp only [ny]; exact ⟨by linarith, b1.2⟩
            · rw [h7, nx_b1] at h2; exact absurd h2 (lt_irrefl _)
            · rw [h6, nx_b1] at h1; exact absurd h1 (lt_irrefl _)
          · rw [nx_b2] at h2; linarith
        · rw [h4, nx_b2] at h2; linarith [(F.nx_range f.1.2).2]
        · exact absurd h4 (hw2 h3)
        · rw [h4, nx_b2] at h2; linarith [(F.nx_range f.1.2).2]
      refine iff_of_true ?_ hyl.1
      exact (F.sign_const e.2.1 e.2.2 f.2.1 f.2.2 hs hyl.2.ne hbet).2 hyl.2

/-! ### Counting the edges -/

lemma b_ne_b1 : F.b ≠ F.b + 1 := by generalize F.b = b; revert b; decide
lemma b_ne_b2 : F.b ≠ F.b + 2 := by generalize F.b = b; revert b; decide
lemma b1_ne_b2 : F.b + 1 ≠ F.b + 2 := by generalize F.b = b; revert b; decide

noncomputable instance : Fintype F.Edge := Fintype.ofFinite _

open Classical in
/-- The edge between two adjacent nodes. -/
noncomputable def toEdge (v w : Node n) (h : P.Adj v w) : F.Edge :=
  if hlt : F.nx v < F.nx w then ⟨(v, w), hlt, h⟩
  else ⟨(w, v), lt_of_le_of_ne (not_lt.1 hlt) fun e => h.ne (F.nx_injective e).symm, h.symm⟩

lemma toEdge_cases (v w : Node n) (h : P.Adj v w) : (F.toEdge v w h).1 = (v, w) ∨ (F.toEdge v w h).1 = (w, v) := by
  unfold toEdge; split
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma toEdge_inj {v w v' w' : Node n} {h : P.Adj v w} {h' : P.Adj v' w'} (e : F.toEdge v w h = F.toEdge v' w' h') :
    (v = v' ∧ w = w') ∨ (v = w' ∧ w = v') := by
  have e := congrArg Subtype.val e
  rcases F.toEdge_cases v w h with h1 | h1 <;> rcases F.toEdge_cases v' w' h' with h2 | h2 <;>
    rw [h1, h2, Prod.mk.injEq] at e
  · exact Or.inl e
  · exact Or.inr e
  · exact Or.inr e.symm
  · exact Or.inl e.symm

lemma succ_ne (s : Fin 3) : s ≠ s + 1 := by revert s; decide

/-- The contacts and the three edges between the sides, as edges of the drawing. -/
noncomputable def edgeOf : P.sideContacts ⊕ P.discContacts ⊕ Fin 3 → F.Edge
  | .inl p => F.toEdge (.inr p.1.1) (.inl p.1.2) (mem_sideContacts.1 p.2)
  | .inr (.inl p) => F.toEdge (.inr p.1.1) (.inr p.1.2)
      ⟨(mem_discContacts.1 p.2).1.ne, (mem_discContacts.1 p.2).2⟩
  | .inr (.inr s) => F.toEdge (.inl s) (.inl (s + 1)) (succ_ne s)

lemma edgeOf_injective : Function.Injective F.edgeOf := by
  rintro (⟨⟨i, k⟩, hp⟩ | ⟨⟨i, j⟩, hp⟩ | s) (⟨⟨i', k'⟩, hp'⟩ | ⟨⟨i', j'⟩, hp'⟩ | s') e <;>
    simp only [edgeOf] at e <;>
    have e := F.toEdge_inj e <;>
    simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_and, and_false, or_false] at e
  · obtain ⟨rfl, rfl⟩ := e; rfl
  · have h1 := (mem_discContacts.1 hp).1
    have h2 := (mem_discContacts.1 hp').1
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1 h2.asymm
  · have : ∀ s s' : Fin 3, (s = s' ∧ s + 1 = s' + 1) ∨ (s = s' + 1 ∧ s + 1 = s') → s = s' := by decide
    rw [this s s' e]

lemma card_edge (hP : P.Optimal) : 3 * n + 3 ≤ Fintype.card F.Edge := by
  have h1 := hP.three_mul_le_contacts F.r_pos
  have h2 := Fintype.card_le_of_injective _ F.edgeOf_injective
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at h2
  omega

lemma hasLeft (hP : P.Optimal) : F.drawing.HasLeft := by
  intro v w hw
  have hM := F.M_pos
  have hb : F.nx (.inl F.b) < F.nx (.inl (F.b + 1)) ∧ F.nx (.inl F.b) < F.nx (.inl (F.b + 2)) := by
    rw [nx_b, nx_b1, nx_b2]; constructor <;> linarith
  rcases v with k | i
  · rcases F.side_cases k with rfl | rfl | rfl
    · have := (F.nx_range w).1
      rw [← nx_b] at this
      exact absurd hw (not_lt.2 this)
    · exact ⟨⟨(.inl F.b, _), hb.1, F.b_ne_b1 ⟩, rfl⟩
    · exact ⟨⟨(.inl F.b, _), hb.2, F.b_ne_b2⟩, rfl⟩
  · have hd := F.d_sq
    rcases hP.locked_dir i (-F.d.1, -F.d.2) (by simp only; nlinarith) with ⟨k, hk, hpos⟩ | ⟨j, hj, hk, hpos⟩
    · have hneg : dot F.d (T.normal k) < 0 := by simp only [dot] at *; linarith
      rcases F.side_cases k with rfl | rfl | rfl
      · exact ⟨⟨(.inl F.b, .inr i), by rw [nx_b]; exact (F.ctr_lt i).1, hk⟩, rfl⟩
      · exact absurd F.right₁ hneg.asymm
      · exact absurd F.right₂ hneg.asymm
    · refine ⟨⟨(.inr j, .inr i), ?_, Adj.symm ⟨hj.symm, hk⟩⟩, rfl⟩
      simp only [nx, dot, ctr, Disc.centre] at *; linarith

lemma hasRight (hP : P.Optimal) : F.drawing.flipX.HasLeft := by
  intro v w hw
  have hw : F.nx v < F.nx w := neg_lt_neg_iff.1 hw
  have hM := F.M_pos
  have hb : F.nx (.inl F.b) < F.nx (.inl (F.b + 1)) ∧ F.nx (.inl (F.b + 1)) < F.nx (.inl (F.b + 2)) := by
    rw [nx_b, nx_b1, nx_b2]; constructor <;> linarith
  rcases v with k | i
  · rcases F.side_cases k with rfl | rfl | rfl
    · exact ⟨⟨(.inl F.b, .inl (F.b + 1)), hb.1, F.b_ne_b1⟩, rfl⟩
    · exact ⟨⟨(.inl (F.b + 1), .inl (F.b + 2)), hb.2, F.b1_ne_b2⟩, rfl⟩
    · have := (F.nx_range w).2
      rw [← nx_b2] at this
      exact absurd hw (not_lt.2 this)
  · have hd := F.d_sq
    rcases hP.locked_dir i F.d hd.ne' with ⟨k, hk, hpos⟩ | ⟨j, hj, hk, hpos⟩
    · have hpos : 0 < dot F.d (T.normal k) := by simp only [dot] at *; linarith
      rcases F.side_cases k with rfl | rfl | rfl
      · exact absurd F.left hpos.asymm
      · exact ⟨⟨(.inr i, .inl (F.b + 1)), by rw [nx_b1]; exact (F.ctr_lt i).2, hk⟩, rfl⟩
      · exact ⟨⟨(.inr i, .inl (F.b + 2)), by rw [nx_b2]; have := (F.ctr_lt i).2; simp only [nx]; linarith, hk⟩, rfl⟩
    · refine ⟨⟨(.inr i, .inr j), ?_, hj.symm, hk⟩, rfl⟩
      simp only [nx, dot, ctr, Disc.centre] at *; linarith

/-- The outermost sides see nothing, and side `b + 1` sees nothing below it. -/
lemma sees_cases {p : Node n × Bool} (h : F.drawing.Sees p) :
    (∃ i, p.1 = .inr i) ∨ p = (.inl (F.b + 1), true) := by
  obtain ⟨v, c⟩ := p
  rcases v with k | i
  swap
  · exact Or.inl ⟨i, rfl⟩
  right
  have hs : ∃ f : F.Edge, F.nx f.1.1 < F.nx (.inl k) ∧ F.nx (.inl k) < F.nx f.1.2 ∧
      (c = false → F.hgt f.1.1 f.1.2 (F.nx (.inl k)) < -F.K) := by
    cases c
    · simp only [Drawing.Sees, Bool.false_eq_true, ite_false] at h
      obtain ⟨f, h1, h2, h3⟩ := h; exact ⟨f, h1, h2, fun _ => h3⟩
    · simp only [Drawing.Sees, ite_true] at h
      obtain ⟨f, h1, h2, h3⟩ := h; exact ⟨f, h1, h2, by simp⟩
  obtain ⟨f, h1, h2, h3⟩ := hs
  have r1 := (F.nx_range f.1.1).1
  have r2 := (F.nx_range f.1.2).2
  rcases F.side_cases k with rfl | rfl | rfl
  · rw [nx_b] at h1; linarith
  · cases c
    · exfalso
      have h3 := h3 rfl
      rcases F.edge_cases f.2.1 f.2.2 with ⟨i, q, c⟩ | c
      · linarith [(c.bound h1.le h2.le).1]
      · have hK := F.K_pos
        rcases c with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] at h3 <;> linarith
    · rfl
  · rw [nx_b2] at h2; linarith

lemma card_sees [DecidablePred F.drawing.Sees] : (Finset.univ.filter F.drawing.Sees).card ≤ 2 * n + 1 := by
  classical
  have hsub : Finset.univ.filter F.drawing.Sees ⊆
      insert (.inl (F.b + 1), true) ((Finset.univ : Finset (Fin n × Bool)).image fun p => (.inr p.1, p.2)) := by
    intro p hp
    rcases F.sees_cases (Finset.mem_filter.1 hp).2 with ⟨i, hi⟩ | h
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, p.2), Finset.mem_univ _, by rw [← hi]⟩)
    · exact h ▸ Finset.mem_insert_self _ _
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin n × Bool)).card + 1 := by gcongr; exact Finset.card_image_le
    _ = 2 * n + 1 := by simp [mul_comm]

lemma card_verts (Q : Node n → Prop) [DecidablePred Q] (u : Node n) (hu : ¬ Q u) :
    (Finset.univ.filter Q).card ≤ n + 2 := by
  classical
  have hsub : Finset.univ.filter Q ⊆ Finset.univ.erase u := fun v hv =>
    Finset.mem_erase.2 ⟨fun e => hu (e ▸ (Finset.mem_filter.1 hv).2), Finset.mem_univ _⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at this
  omega

lemma no_right : ¬ ∃ e, F.drawing.l e = .inl (F.b + 2) := by
  rintro ⟨e, he⟩
  have h1 := e.2.1
  have h2 := (F.nx_range e.1.2).2
  rw [show e.1.1 = .inl (F.b + 2) from he, nx_b2] at h1; linarith

lemma no_left : ¬ ∃ e, F.drawing.r e = .inl F.b := by
  rintro ⟨e, he⟩
  have h1 := e.2.1
  have h2 := (F.nx_range e.1.1).1
  rw [show e.1.2 = .inl F.b from he, nx_b] at h1; linarith

/-- The number of contacts is at most `3 n + 3`, counting the three pairs of sides. -/
theorem card_edge_le (hP : P.Optimal) : Fintype.card F.Edge ≤ 3 * n + 3 := by
  have h : Fintype.card F.Edge ≤ (n + 2) + (2 * n + 1) :=
    Drawing.card_edges_le (F.hasLeft hP) (card_verts _ _ F.no_right) F.card_sees
  exact h.trans (by omega)

/-- **The contact drawing of an optimal packing is full.** -/
theorem full (hP : P.Optimal) : F.drawing.Full := by
  have hE := F.card_edge hP
  refine ⟨F.hasLeft hP, F.hasRight hP, ?_, ?_⟩
  · intro _ _
    refine (Nat.add_le_add (card_verts (fun v => ∃ e, F.drawing.l e = v) _ F.no_right) F.card_sees).trans ?_
    exact le_trans (by omega) hE
  · intro _ _
    refine (Nat.add_le_add (card_verts (fun v => ∃ e, F.drawing.r e = v) _ F.no_left) F.card_sees).trans ?_
    exact le_trans (by omega) hE

end Frame

end Packing

end Malfatti
