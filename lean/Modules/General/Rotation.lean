import Modules.General.Drawing

/-!
# Every corner of a full drawing is a triangle

A drawing is `Full` when it has as many edges as the count in `Drawing.exists_corner_of_sees` allows.
Then every vertex `z` that sees an edge `f` directly above it is joined to both ends of `f` (`FaceUp`),
and the same below. `D.Next u e f` says that `f` is the next edge after `e` anticlockwise around `u`.
The main result is `Full.next_closes`: if `f` follows `e` around `u`, their other ends are joined by an edge `g`
that closes the triangle, and the rotation at the other two vertices agrees.
-/

namespace Malfatti

namespace Drawing

variable {V E : Type*} {D : Drawing V E}

lemma flipX_flipX (D : Drawing V E) : D.flipX.flipX = D := by
  cases D; simp [flipX]

lemma flipY_flipY (D : Drawing V E) : D.flipY.flipY = D := by
  cases D; simp [flipY]

lemma flipX_flipY (D : Drawing V E) : D.flipY.flipX = D.flipX.flipY := rfl

lemma flipX_sees {p : V × Bool} : D.flipX.Sees p ↔ D.Sees p := by
  simp only [Sees, flipX_under, flipX_over]

lemma flipX_nearest {z : V} {f : E} {b : Bool} : D.flipX.Nearest z f b ↔ D.Nearest z f b := by
  simp only [Nearest, flipX_under, flipX_over, flipX_lt]

lemma Corner.unique_right {e f f' : E} (h : D.Corner e f) (h' : D.Corner e f') : f = f' := by
  by_contra hne
  rcases lt_or_lt_of_l hne (h.1.symm.trans h'.1) with H | H
  · exact h'.2.2 f (h.1.symm.trans h'.1) h.2.1 H
  · exact h.2.2 f' (h'.1.symm.trans h.1) h'.2.1 H

/-- Edges with the same right end are comparable. -/
lemma lt_or_lt_of_r {e f : E} (hne : e ≠ f) (hr : D.r e = D.r f) : D.Lt e f ∨ D.Lt f e := by
  simpa only [flipX_lt] using lt_or_lt_of_l (D := D.flipX) hne hr

/-- An edge that is not the topmost one at its left end is the lower edge of a corner. -/
lemma exists_corner_above [Fintype E] {e g : E} (hl : D.l g = D.l e) (hg : D.Lt e g) : ∃ f, D.Corner e f := by
  obtain ⟨f, hf⟩ := exists_corner (D := D.flipY) hl (flipY_lt.2 hg)
  exact ⟨f, by simpa only [flipY_flipY] using hf.flipY⟩

/-! ### Triangles -/

/-- `z` is the middle vertex of a triangle below the edge `f`: `e` joins `z` to the left end of `f` and
`e'` to its right end, and nothing is in between. -/
structure FaceUp (D : Drawing V E) (z : V) (e e' f : E) : Prop where
  re : D.r e = z
  le : D.l e' = z
  corner : D.Corner e f
  cornerL : D.flipX.Corner e' f

lemma FaceUp.flipX {z : V} {e e' f : E} (h : D.FaceUp z e e' f) : D.flipX.FaceUp z e' e f :=
  ⟨h.le, h.re, h.cornerL, by rw [flipX_flipX]; exact h.corner⟩

variable (D) in
/-- The drawing has as many edges as possible: every vertex but the leftmost (rightmost) has an edge to the
left (right), and both counts of `exists_corner_of_sees` are tight. -/
structure Full [Fintype V] [Fintype E] : Prop where
  hL : D.HasLeft
  hR : D.flipX.HasLeft
  cardL : ∀ [DecidablePred fun v => ∃ e, D.l e = v] [DecidablePred D.Sees],
    (Finset.univ.filter fun v => ∃ e, D.l e = v).card + (Finset.univ.filter D.Sees).card ≤ Fintype.card E
  cardR : ∀ [DecidablePred fun v => ∃ e, D.r e = v] [DecidablePred D.Sees],
    (Finset.univ.filter fun v => ∃ e, D.r e = v).card + (Finset.univ.filter D.Sees).card ≤ Fintype.card E

section Full

variable [Fintype V] [Fintype E]

lemma Full.flipX (h : D.Full) : D.flipX.Full where
  hL := h.hR
  hR := by rw [flipX_flipX]; exact h.hL
  cardL := by
    intro _ _
    classical
    have hs : (Finset.univ.filter D.flipX.Sees) = Finset.univ.filter D.Sees :=
      Finset.filter_congr fun p _ => flipX_sees
    rw [hs]
    convert h.cardR using 3
    exact Finset.filter_congr fun _ _ => Iff.rfl
  cardR := by
    intro _ _
    classical
    have hs : (Finset.univ.filter D.flipX.Sees) = Finset.univ.filter D.Sees :=
      Finset.filter_congr fun p _ => flipX_sees
    rw [hs]
    convert h.cardL using 3
    exact Finset.filter_congr fun _ _ => Iff.rfl

/-- A vertex that sees an edge above it is the middle vertex of a triangle. -/
theorem Full.exists_faceUp (h : D.Full) {z : V} (hz : D.Sees (z, true)) :
    ∃ e e' f, D.FaceUp z e e' f ∧ D.Nearest z f true := by
  classical
  obtain ⟨f, hf, hm⟩ := exists_corner_of_sees h.hL h.cardL hz
  obtain ⟨f', hf', hm'⟩ := exists_corner_of_sees h.flipX.hL h.flipX.cardL (flipX_sees.2 hz)
  obtain ⟨e, hc, H⟩ := mid_spec h.hL hf
  obtain ⟨e', hc', H'⟩ := mid_spec h.flipX.hL hf'
  rcases H with ⟨m, -, k⟩ | ⟨m, -, k⟩
  swap
  · rw [m] at hm; simp at hm
  rcases H' with ⟨m', -, k'⟩ | ⟨m', -, k'⟩
  swap
  · rw [m'] at hm'; simp at hm'
  rw [m, Prod.mk.injEq] at hm
  rw [m', Prod.mk.injEq] at hm'
  have k' := flipX_nearest.1 k'
  rw [hm.1] at k
  rw [hm'.1] at k'
  obtain rfl := k.unique k'
  exact ⟨e, e', f, ⟨hm.1, hm'.1, hc, hc'⟩, k⟩

/-- A vertex that sees an edge below it is the middle vertex of a triangle. -/
theorem Full.exists_faceDown (h : D.Full) {z : V} (hz : D.Sees (z, false)) :
    ∃ e e' f, D.flipY.FaceUp z e e' f ∧ D.Nearest z f false := by
  classical
  obtain ⟨f, hf, hm⟩ := exists_corner_of_sees h.hL h.cardL hz
  obtain ⟨f', hf', hm'⟩ := exists_corner_of_sees h.flipX.hL h.flipX.cardL (flipX_sees.2 hz)
  obtain ⟨e, hc, H⟩ := mid_spec h.hL hf
  obtain ⟨e', hc', H'⟩ := mid_spec h.flipX.hL hf'
  rcases H with ⟨m, -, k⟩ | ⟨m, -, k⟩
  · rw [m] at hm; simp at hm
  rcases H' with ⟨m', -, k'⟩ | ⟨m', -, k'⟩
  · rw [m'] at hm'; simp at hm'
  rw [m, Prod.mk.injEq] at hm
  rw [m', Prod.mk.injEq] at hm'
  have k' := flipX_nearest.1 k'
  rw [hm.1] at k
  rw [hm'.1] at k'
  obtain rfl := k.unique k'
  exact ⟨f, f', e, ⟨hm.1, hm'.1, hc.flipY, hc'.flipY⟩, k⟩

end Full

/-! ### Rotation around a vertex -/

/-- `D.Next u e f`: anticlockwise around `u`, the edge `f` comes right after `e`. -/
inductive Next (D : Drawing V E) (u : V) : E → E → Prop
  /-- Two consecutive edges to the right: upwards. -/
  | rr {e f} : D.Corner e f → D.l f = u → Next D u e f
  /-- Two consecutive edges to the left: downwards. -/
  | ll {e f} : D.flipX.Corner f e → D.r e = u → Next D u e f
  /-- From the topmost edge on the right to the topmost edge on the left. -/
  | up {e f} : D.l e = u → (∀ g, D.l g = u → ¬ D.Lt e g) → D.r f = u → (∀ g, D.r g = u → ¬ D.Lt f g) →
      D.Sees (u, true) → Next D u e f
  /-- From the lowest edge on the left to the lowest edge on the right. -/
  | down {e f} : D.r e = u → (∀ g, D.r g = u → ¬ D.Lt g e) → D.l f = u → (∀ g, D.l g = u → ¬ D.Lt g f) →
      D.Sees (u, false) → Next D u e f

/-- In the drawing reflected in a horizontal line the rotation is reversed. -/
lemma Next.flipY {u : V} {e f : E} (h : D.Next u e f) : D.flipY.Next u f e := by
  cases h with
  | rr hc hl => exact .rr hc.flipY (hc.1.trans hl)
  | ll hc hr => exact .ll (e := f) (f := e) (by rw [flipX_flipY]; exact hc.flipY) (hc.1.trans hr)
  | up h1 h2 h3 h4 h5 =>
    refine .down h3 (fun g hg h => h4 g hg (flipY_lt.1 h)) h1 (fun g hg h => h2 g hg (flipY_lt.1 h)) ?_
    simpa [Sees, flipY_over, flipY_under] using h5
  | down h1 h2 h3 h4 h5 =>
    refine .up h3 (fun g hg h => h4 g hg (flipY_lt.1 h)) h1 (fun g hg h => h2 g hg (flipY_lt.1 h)) ?_
    simpa [Sees, flipY_over, flipY_under] using h5

lemma Next.of_flipY {u : V} {e f : E} (h : D.flipY.Next u e f) : D.Next u f e := by
  have := h.flipY
  rwa [flipY_flipY] at this

/-- In the drawing reflected in a vertical line the rotation is reversed. -/
lemma Next.flipX {u : V} {e f : E} (h : D.Next u e f) : D.flipX.Next u f e := by
  cases h with
  | rr hc hl => exact .ll (by rw [flipX_flipX]; exact hc) hl
  | ll hc hr => exact .rr hc hr
  | up h1 h2 h3 h4 h5 =>
    exact .up h3 (fun g hg h => h4 g hg (flipX_lt.1 h)) h1 (fun g hg h => h2 g hg (flipX_lt.1 h))
      (flipX_sees.2 h5)
  | down h1 h2 h3 h4 h5 =>
    exact .down h3 (fun g hg h => h4 g hg (flipX_lt.1 h)) h1 (fun g hg h => h2 g hg (flipX_lt.1 h))
      (flipX_sees.2 h5)

/-- An edge has at most one successor around each of its ends. -/
lemma Next.unique {u : V} {e f f' : E} (h : D.Next u e f) (h' : D.Next u e f') : f = f' := by
  have hx := D.x_lt e
  cases h with
  | rr hc hl =>
    cases h' with
    | rr hc' _ => exact hc.unique_right hc'
    | ll _ hr' => rw [hc.1, hl, hr'] at hx; exact absurd hx (lt_irrefl _)
    | up _ h2 => exact absurd hc.2.1 (h2 _ hl)
    | down hr' => rw [hc.1, hl, hr'] at hx; exact absurd hx (lt_irrefl _)
  | ll hc hr =>
    cases h' with
    | rr hc' hl' => rw [hc'.1, hl', hr] at hx; exact absurd hx (lt_irrefl _)
    | ll hc' _ =>
      by_contra hne
      have e1 : D.r f = D.r e := hc.1
      have e2 : D.r f' = D.r e := hc'.1
      rcases lt_or_lt_of_r hne (e1.trans e2.symm) with H | H
      · exact hc.2.2 f' e2 (flipX_lt.2 H) hc'.2.1
      · exact hc'.2.2 f e1 (flipX_lt.2 H) hc.2.1
    | up hl' => rw [hl', hr] at hx; exact absurd hx (lt_irrefl _)
    | down _ h2 => exact absurd (flipX_lt.1 hc.2.1) (h2 _ (Eq.trans hc.1 hr))
  | up h1 h2 h3 h4 =>
    cases h' with
    | rr hc' hl' => exact absurd hc'.2.1 (h2 _ hl')
    | ll _ hr' => rw [h1, hr'] at hx; exact absurd hx (lt_irrefl _)
    | up _ _ h3' h4' =>
      by_contra hne
      rcases lt_or_lt_of_r hne (h3.trans h3'.symm) with H | H
      · exact h4 _ h3' H
      · exact h4' _ h3 H
    | down hr' => rw [h1, hr'] at hx; exact absurd hx (lt_irrefl _)
  | down h1 h2 h3 h4 =>
    cases h' with
    | rr hc' hl' => rw [hc'.1, hl', h1] at hx; exact absurd hx (lt_irrefl _)
    | ll hc' hr' => exact absurd (flipX_lt.1 hc'.2.1) (h2 _ (Eq.trans hc'.1 hr'))
    | up hl' => rw [hl', h1] at hx; exact absurd hx (lt_irrefl _)
    | down _ _ h3' h4' =>
      by_contra hne
      rcases lt_or_lt_of_l hne (h3.trans h3'.symm) with H | H
      · exact h4' _ h3 H
      · exact h4 _ h3' H

/-- An edge has at most one predecessor around each of its ends. -/
lemma Next.unique_prev {u : V} {e e' f : E} (h : D.Next u e f) (h' : D.Next u e' f) : e = e' :=
  h.flipY.unique h'.flipY

/-- The end of `e` other than `u`. -/
noncomputable def other (D : Drawing V E) [DecidableEq V] (u : V) (e : E) : V := if D.l e = u then D.r e else D.l e

lemma FaceUp.nexts [Fintype V] (hL : D.HasLeft) (hR : D.flipX.HasLeft) {z : V} {e e' f : E} (h : D.FaceUp z e e' f) :
    D.Next z e' e ∧ D.Next (D.r f) f e' ∧ D.Next (D.l f) e f := by
  have h1 : D.x (D.r e) < D.x (D.r f) := by
    have := D.x_lt e'
    rwa [h.le, ← h.re, show D.r e' = D.r f from h.cornerL.1] at this
  have h2 : D.flipX.x (D.flipX.r e') < D.flipX.x (D.flipX.r f) := by
    have := D.x_lt e
    rw [h.re, ← h.le, h.corner.1] at this
    exact neg_lt_neg this
  refine ⟨.up h.le (fun g hg hlt => ?_) h.re (fun g hg => h.corner.topmost hL h1 (hg.trans h.re.symm)) ?_,
    .ll h.cornerL rfl, .rr h.corner rfl⟩
  · exact h.cornerL.topmost hR h2 (g := g) (hg.trans h.le.symm) (flipX_lt.2 hlt)
  · have := (lt_iff_under_r (h.corner.1 ▸ D.x_lt e) h1).1 h.corner.2.1
    simpa [Sees, ← h.re] using ⟨f, this⟩

/-- **Every corner closes to a triangle.** If `f` follows `e` around `u`, there is an edge `g` with
`e` after `g` around the other end of `e`, and `g` after `f` around the other end of `f`; so `g` joins
the other ends of `e` and `f`. -/
theorem Full.next_closes [Fintype V] [Fintype E] [DecidableEq V] (h : D.Full) {u : V} {e f : E} (hn : D.Next u e f) :
    ∃ g, D.Next (D.other u e) g e ∧ D.Next (D.other u f) f g ∧
      ((D.l g = D.other u e ∧ D.r g = D.other u f) ∨ (D.l g = D.other u f ∧ D.r g = D.other u e)) := by
  -- the three rotations of a triangle
  have up : ∀ {z e e' f}, D.FaceUp z e e' f → ∀ {a b}, ((a = e' ∧ b = e ∧ u = z) ∨
      (a = f ∧ b = e' ∧ u = D.r f) ∨ (a = e ∧ b = f ∧ u = D.l f)) →
      ∃ g, D.Next (D.other u a) g a ∧ D.Next (D.other u b) b g ∧
        ((D.l g = D.other u a ∧ D.r g = D.other u b) ∨ (D.l g = D.other u b ∧ D.r g = D.other u a)) := by
    intro z e e' f hF a b hab
    obtain ⟨n1, n2, n3⟩ := hF.nexts h.hL h.hR
    have x1 := D.x_lt e; have x2 := D.x_lt e'; have x3 := D.x_lt f
    have q1 := hF.re; have q2 := hF.le; have q3 := hF.corner.1
    have q4 : D.r e' = D.r f := hF.cornerL.1
    have ne1 : D.l e ≠ z := fun h => by rw [q1, h] at x1; exact lt_irrefl _ x1
    have ne2 : D.l f ≠ D.r f := fun h => by rw [h] at x3; exact lt_irrefl _ x3
    have ne3 : z ≠ D.r f := fun h => by rw [q2, q4, h] at x2; exact lt_irrefl _ x2
    rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have o1 : D.other u a = D.r f := by simp [other, q2, q4]
      have o2 : D.other u b = D.l f := by rw [other, ite_eq_right ne1, q3]
      rw [o1, o2]; exact ⟨f, n2, n3, Or.inr ⟨rfl, rfl⟩⟩
    · have o1 : D.other (D.r a) a = D.l a := by simp [other, ne2]
      have o2 : D.other (D.r a) b = z := by simp [other, q2, ne3]
      rw [o1, o2]; exact ⟨e, n3, n1, Or.inl ⟨q3, q1⟩⟩
    · have o1 : D.other (D.l b) a = z := by simp [other, q3, q1]
      have o2 : D.other (D.l b) b = D.r b := by simp [other]
      rw [o1, o2]; exact ⟨e', n1, n2, Or.inl ⟨q2, q4⟩⟩
  have down : ∀ {z e e' f}, D.flipY.FaceUp z e e' f → ∀ {a b}, ((a = e ∧ b = e' ∧ u = z) ∨
      (a = e' ∧ b = f ∧ u = D.r f) ∨ (a = f ∧ b = e ∧ u = D.l f)) →
      ∃ g, D.Next (D.other u a) g a ∧ D.Next (D.other u b) b g ∧
        ((D.l g = D.other u a ∧ D.r g = D.other u b) ∨ (D.l g = D.other u b ∧ D.r g = D.other u a)) := by
    intro z e e' f hF a b hab
    obtain ⟨n1, n2, n3⟩ := FaceUp.nexts (D := D.flipY) h.hL h.hR hF
    replace n1 : D.Next z e e' := n1.of_flipY
    replace n2 : D.Next (D.r f) e' f := n2.of_flipY
    replace n3 : D.Next (D.l f) f e := n3.of_flipY
    have x1 := D.x_lt e; have x2 := D.x_lt e'; have x3 := D.x_lt f
    have q1 : D.r e = z := hF.re
    have q2 : D.l e' = z := hF.le
    have q3 : D.l e = D.l f := hF.corner.1
    have q4 : D.r e' = D.r f := hF.cornerL.1
    have ne1 : D.l e ≠ z := fun h => by rw [q1, h] at x1; exact lt_irrefl _ x1
    have ne2 : D.l f ≠ D.r f := fun h => by rw [h] at x3; exact lt_irrefl _ x3
    have ne3 : z ≠ D.r f := fun h => by rw [q2, q4, h] at x2; exact lt_irrefl _ x2
    rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have o1 : D.other u a = D.l f := by rw [other, ite_eq_right ne1, q3]
      have o2 : D.other u b = D.r f := by simp [other, q2, q4]
      rw [o1, o2]; exact ⟨f, n3, n2, Or.inl ⟨rfl, rfl⟩⟩
    · have o1 : D.other (D.r b) a = z := by simp [other, q2, ne3]
      have o2 : D.other (D.r b) b = D.l b := by simp [other, ne2]
      rw [o1, o2]; exact ⟨e, n1, n3, Or.inr ⟨q3, q1⟩⟩
    · have o1 : D.other (D.l a) a = D.r a := by simp [other]
      have o2 : D.other (D.l a) b = z := by simp [other, q3, q1]
      rw [o1, o2]; exact ⟨e', n2, n1, Or.inr ⟨q2, q4⟩⟩
  -- a corner to the right
  have right : ∀ {D : Drawing V E}, D.Full → ∀ {e f}, D.Corner e f →
      (∃ e', D.FaceUp (D.r e) e e' f) ∨ (∃ e', D.flipY.FaceUp (D.r f) f e' e) := by
    intro D h e f hc
    rcases hc.nearest h.hL with ⟨-, k⟩ | ⟨-, k⟩
    · have hs : D.Sees (D.r e, true) := by
        simp only [Nearest, ite_true] at k; simpa [Sees] using ⟨f, k.1⟩
      obtain ⟨e₁, e', f₁, hF, k₁⟩ := h.exists_faceUp hs
      obtain rfl := k.unique k₁
      obtain rfl : e₁ = e := D.ext _ _ (hF.corner.1.trans hc.1.symm) hF.re
      exact Or.inl ⟨e', hF⟩
    · have hs : D.Sees (D.r f, false) := by
        simp only [Nearest, Bool.false_eq_true, ite_false] at k; simpa [Sees] using ⟨e, k.1⟩
      obtain ⟨e₁, e', f₁, hF, k₁⟩ := h.exists_faceDown hs
      obtain rfl := k.unique k₁
      obtain rfl : e₁ = f := D.ext _ _ (Eq.trans hF.corner.1 hc.1) hF.re
      exact Or.inr ⟨e', hF⟩
  cases hn with
  | rr hc hl =>
    rcases right h hc with ⟨e', hF⟩ | ⟨e', hF⟩
    · exact up hF (Or.inr (Or.inr ⟨rfl, rfl, hl.symm⟩))
    · exact down hF (Or.inr (Or.inr ⟨rfl, rfl, (hc.1.trans hl).symm⟩))
  | ll hc hr =>
    rcases right h.flipX hc with ⟨e', hF⟩ | ⟨e', hF⟩
    · have hF' := hF.flipX
      rw [flipX_flipX] at hF'
      exact up hF' (Or.inr (Or.inl ⟨rfl, rfl, hr.symm⟩))
    · have hF' := hF.flipX
      rw [flipX_flipY, flipX_flipX] at hF'
      exact down hF' (Or.inr (Or.inl ⟨rfl, rfl, (Eq.trans hc.1 hr).symm⟩))
  | up h1 h2 h3 h4 h5 =>
    obtain ⟨e₁, e₂, f₁, hF, -⟩ := h.exists_faceUp h5
    obtain ⟨n1, -, -⟩ := hF.nexts h.hL h.hR
    have hn : D.Next u e f := .up h1 h2 h3 h4 h5
    have : e₁ = f := by
      by_contra hne
      have ht : ∀ g, D.r g = u → ¬ D.Lt e₁ g := by
        have xx := D.x_lt e₂
        rw [hF.le, ← hF.re, show D.r e₂ = D.r f₁ from hF.cornerL.1] at xx
        exact fun g hg => hF.corner.topmost h.hL xx (hg.trans hF.re.symm)
      rcases lt_or_lt_of_r hne (hF.re.trans h3.symm) with H | H
      · exact ht _ h3 H
      · exact h4 _ hF.re H
    subst this
    obtain rfl := n1.unique_prev hn
    exact up hF (Or.inl ⟨rfl, rfl, rfl⟩)
  | down h1 h2 h3 h4 h5 =>
    obtain ⟨e₁, e₂, f₁, hF, -⟩ := h.exists_faceDown h5
    obtain ⟨n1, -, -⟩ := FaceUp.nexts (D := D.flipY) h.hL h.hR hF
    replace n1 : D.Next u e₁ e₂ := n1.of_flipY
    have hn : D.Next u e f := .down h1 h2 h3 h4 h5
    have : e₁ = e := by
      by_contra hne
      have ht : ∀ g, D.r g = u → ¬ D.Lt g e₁ := by
        have xx := D.x_lt e₂
        rw [show D.l e₂ = u from hF.le, ← show D.r e₁ = u from hF.re,
          show D.r e₂ = D.r f₁ from hF.cornerL.1] at xx
        exact fun g hg hlt => Corner.topmost (D := D.flipY) h.hL hF.corner xx (g := g)
          (Eq.trans hg (Eq.symm hF.re)) (flipY_lt.2 hlt)
      rcases lt_or_lt_of_r (D := D) hne (Eq.trans hF.re h1.symm) with H | H
      · exact h2 _ hF.re H
      · exact ht _ h1 H
    subst this
    obtain rfl := n1.unique hn
    exact down hF (Or.inl ⟨rfl, rfl, rfl⟩)

end Drawing

end Malfatti
