import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Plane drawings with `x`-monotone edges

A `Drawing` is a finite graph drawn in the plane so that every edge is the graph of a function over the
interval between the abscissae of its two ends, and two edges never cross. All vertices have different
abscissae. We prove the counting argument behind "a maximal planar graph is a triangulation" without
Euler's formula:

* a **corner** is a pair of consecutive edges leaving a vertex `v` to the right. It is recorded by its
  upper edge `f`; the lower one is `pred f`;
* the end `z` of the shorter of the two edges sees the longer one directly above (or below) itself
  (`lowest_above`), so sending the corner to `(z, up)` (or `(z, down)`) is injective;
* a graph with `E` edges and `V` vertices has `E - (V - 1)` such corners, and the same number of
  corners to the left. If this is at least the number of pairs `(z, up)`, `(z, down)` with something
  to see, both maps are surjective, and `z` is the middle vertex of a triangle (`exists_faceUp`).
-/

namespace Malfatti

/-- A plane drawing with `x`-monotone edges and no crossings. Edge `e` goes from `l e` to `r e` and is the
graph of `h e` over the open interval between their abscissae. -/
structure Drawing (V E : Type*) where
  /-- Abscissa of a vertex. -/
  x : V → ℝ
  /-- Ordinate of a vertex. -/
  y : V → ℝ
  /-- Left end of an edge. -/
  l : E → V
  /-- Right end of an edge. -/
  r : E → V
  /-- Height of an edge over a point of its span. -/
  h : E → ℝ → ℝ
  x_inj : Function.Injective x
  x_lt : ∀ e, x (l e) < x (r e)
  /-- There are no double edges. -/
  ext : ∀ e f, l e = l f → r e = r f → e = f
  /-- Of two edges, one stays below the other on their common span. -/
  order : ∀ e f, e ≠ f →
    (∀ s, x (l e) < s → s < x (r e) → x (l f) < s → s < x (r f) → h e s < h f s) ∨
    (∀ s, x (l e) < s → s < x (r e) → x (l f) < s → s < x (r f) → h f s < h e s)
  /-- No vertex lies on an edge. -/
  off : ∀ e v, x (l e) < x v → x v < x (r e) → h e (x v) ≠ y v
  /-- An edge leaves its left end on the correct side of the edges passing there. -/
  left_end : ∀ e f, x (l f) < x (l e) → x (l e) < x (r f) →
    ∀ s, x (l e) < s → s < x (r e) → s < x (r f) → (h e s < h f s ↔ y (l e) < h f (x (l e)))
  /-- An edge reaches its right end on the correct side of the edges passing there. -/
  right_end : ∀ e f, x (l f) < x (r e) → x (r e) < x (r f) →
    ∀ s, x (l e) < s → s < x (r e) → x (l f) < s → (h e s < h f s ↔ y (r e) < h f (x (r e)))

namespace Drawing

variable {V E : Type*} (D : Drawing V E)

/-- `D.Lt e f`: the edges have a common abscissa in their spans and `e` is below `f`. -/
def Lt (e f : E) : Prop :=
  ∃ s, D.x (D.l e) < s ∧ s < D.x (D.r e) ∧ D.x (D.l f) < s ∧ s < D.x (D.r f) ∧ D.h e s < D.h f s

variable {D}

lemma Lt.ne {e f : E} (h : D.Lt e f) : e ≠ f := by
  rintro rfl; obtain ⟨s, _, _, _, _, h⟩ := h; exact lt_irrefl _ h

lemma Lt.all {e f : E} (h : D.Lt e f) {s : ℝ} (h1 : D.x (D.l e) < s) (h2 : s < D.x (D.r e))
    (h3 : D.x (D.l f) < s) (h4 : s < D.x (D.r f)) : D.h e s < D.h f s := by
  obtain ⟨t, t1, t2, t3, t4, ht⟩ := id h
  rcases D.order e f h.ne with H | H
  · exact H s h1 h2 h3 h4
  · exact absurd (H t t1 t2 t3 t4) ht.asymm

lemma Lt.asymm {e f : E} (h : D.Lt e f) : ¬ D.Lt f e := by
  intro h'
  obtain ⟨t, t1, t2, t3, t4, ht⟩ := id h
  exact ht.asymm (h'.all t3 t4 t1 t2)

/-- Two different edges with overlapping spans are comparable. -/
lemma lt_or_lt {e f : E} (hne : e ≠ f) {s : ℝ} (h1 : D.x (D.l e) < s) (h2 : s < D.x (D.r e))
    (h3 : D.x (D.l f) < s) (h4 : s < D.x (D.r f)) : D.Lt e f ∨ D.Lt f e := by
  rcases D.order e f hne with H | H
  · exact Or.inl ⟨s, h1, h2, h3, h4, H s h1 h2 h3 h4⟩
  · exact Or.inr ⟨s, h3, h4, h1, h2, H s h1 h2 h3 h4⟩

/-- Edges with the same left end are comparable. -/
lemma lt_or_lt_of_l {e f : E} (hne : e ≠ f) (hl : D.l e = D.l f) : D.Lt e f ∨ D.Lt f e := by
  obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min (D.x_lt e) (hl ▸ D.x_lt f))
  rw [lt_min_iff] at hs2
  exact lt_or_lt hne hs1 hs2.1 (hl ▸ hs1) hs2.2

/-- `v` is strictly below the edge `f`, inside its span. -/
def Under (D : Drawing V E) (v : V) (f : E) : Prop :=
  D.x (D.l f) < D.x v ∧ D.x v < D.x (D.r f) ∧ D.y v < D.h f (D.x v)

/-- `v` is strictly above the edge `f`, inside its span. -/
def Over (D : Drawing V E) (v : V) (f : E) : Prop :=
  D.x (D.l f) < D.x v ∧ D.x v < D.x (D.r f) ∧ D.h f (D.x v) < D.y v

lemma under_or_over (v : V) (f : E) (h1 : D.x (D.l f) < D.x v) (h2 : D.x v < D.x (D.r f)) :
    D.Under v f ∨ D.Over v f := by
  rcases lt_or_gt_of_ne (D.off f v h1 h2) with h | h
  · exact Or.inr ⟨h1, h2, h⟩
  · exact Or.inl ⟨h1, h2, h⟩

lemma Under.not_over {v : V} {f : E} (h : D.Under v f) : ¬ D.Over v f := fun h' => h.2.2.asymm h'.2.2

/-- The left end of `e` is under `f` exactly if `e` is below `f`. -/
lemma lt_iff_under_l {e f : E} (h1 : D.x (D.l f) < D.x (D.l e)) (h2 : D.x (D.l e) < D.x (D.r f)) :
    D.Lt e f ↔ D.Under (D.l e) f := by
  constructor
  · rintro ⟨s, s1, s2, s3, s4, hs⟩
    exact ⟨h1, h2, (D.left_end e f h1 h2 s s1 s2 s4).1 hs⟩
  · intro h
    obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min (D.x_lt e) h2)
    rw [lt_min_iff] at hs2
    exact ⟨s, hs1, hs2.1, h1.trans hs1, hs2.2, (D.left_end e f h1 h2 s hs1 hs2.1 hs2.2).2 h.2.2⟩

/-- The right end of `e` is under `f` exactly if `e` is below `f`. -/
lemma lt_iff_under_r {e f : E} (h1 : D.x (D.l f) < D.x (D.r e)) (h2 : D.x (D.r e) < D.x (D.r f)) :
    D.Lt e f ↔ D.Under (D.r e) f := by
  constructor
  · rintro ⟨s, s1, s2, s3, s4, hs⟩
    exact ⟨h1, h2, (D.right_end e f h1 h2 s s1 s2 s3).1 hs⟩
  · intro h
    obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt (D.x_lt e) h1)
    rw [max_lt_iff] at hs1
    exact ⟨s, hs1.1, hs2, hs1.2, hs2.trans h2, (D.right_end e f h1 h2 s hs1.1 hs2 hs1.2).2 h.2.2⟩

lemma gt_iff_over_l {e f : E} (h1 : D.x (D.l f) < D.x (D.l e)) (h2 : D.x (D.l e) < D.x (D.r f)) :
    D.Lt f e ↔ D.Over (D.l e) f := by
  have hne : e ≠ f := by rintro rfl; exact lt_irrefl _ h1
  obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min (D.x_lt e) h2)
  rw [lt_min_iff] at hs2
  have hc := lt_or_lt hne hs1 hs2.1 (h1.trans hs1) hs2.2
  have hu := lt_iff_under_l h1 h2
  constructor
  · intro h
    exact (under_or_over _ _ h1 h2).resolve_left fun h' => h.asymm (hu.2 h')
  · intro h
    exact hc.resolve_left fun h' => (hu.1 h').not_over h

lemma gt_iff_over_r {e f : E} (h1 : D.x (D.l f) < D.x (D.r e)) (h2 : D.x (D.r e) < D.x (D.r f)) :
    D.Lt f e ↔ D.Over (D.r e) f := by
  have hne : e ≠ f := by rintro rfl; exact lt_irrefl _ h2
  obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt (D.x_lt e) h1)
  rw [max_lt_iff] at hs1
  have hc := lt_or_lt hne hs1.1 hs2 hs1.2 (hs2.trans h2)
  have hu := lt_iff_under_r h1 h2
  constructor
  · intro h
    exact (under_or_over _ _ h1 h2).resolve_left fun h' => h.asymm (hu.2 h')
  · intro h
    exact hc.resolve_left fun h' => (hu.1 h').not_over h

/-! ### Mirror images -/

variable (D)

/-- The drawing reflected in a horizontal line. -/
def flipY : Drawing V E where
  x := D.x
  y v := - D.y v
  l := D.l
  r := D.r
  h e s := - D.h e s
  x_inj := D.x_inj
  x_lt := D.x_lt
  ext := D.ext
  order e f hne := by
    rcases D.order e f hne with H | H
    · exact Or.inr fun s h1 h2 h3 h4 => neg_lt_neg (H s h1 h2 h3 h4)
    · exact Or.inl fun s h1 h2 h3 h4 => neg_lt_neg (H s h1 h2 h3 h4)
  off e v h1 h2 h := D.off e v h1 h2 (neg_injective h)
  left_end e f h1 h2 s s1 s2 s3 := by
    have hu := gt_iff_over_l (D := D) (e := e) (f := f) h1 h2
    rw [neg_lt_neg_iff, neg_lt_neg_iff]
    exact ⟨fun h => (hu.1 ⟨s, h1.trans s1, s3, s1, s2, h⟩).2.2,
      fun h => (hu.2 ⟨h1, h2, h⟩).all (h1.trans s1) s3 s1 s2⟩
  right_end e f h1 h2 s s1 s2 s3 := by
    have hu := gt_iff_over_r (D := D) (e := e) (f := f) h1 h2
    rw [neg_lt_neg_iff, neg_lt_neg_iff]
    exact ⟨fun h => (hu.1 ⟨s, s3, s2.trans h2, s1, s2, h⟩).2.2,
      fun h => (hu.2 ⟨h1, h2, h⟩).all s3 (s2.trans h2) s1 s2⟩

/-- The drawing reflected in a vertical line. -/
def flipX : Drawing V E where
  x v := - D.x v
  y := D.y
  l := D.r
  r := D.l
  h e s := D.h e (-s)
  x_inj _ _ h := D.x_inj (neg_injective h)
  x_lt e := neg_lt_neg (D.x_lt e)
  ext e f h1 h2 := D.ext e f h2 h1
  order e f hne := by
    rcases D.order e f hne with H | H
    · exact Or.inl fun s h1 h2 h3 h4 => H (-s) (by linarith) (by linarith) (by linarith) (by linarith)
    · exact Or.inr fun s h1 h2 h3 h4 => H (-s) (by linarith) (by linarith) (by linarith) (by linarith)
  off e v h1 h2 h := D.off e v (by linarith) (by linarith) (by rwa [neg_neg] at h)
  left_end e f h1 h2 s s1 s2 s3 := by
    rw [neg_neg]
    exact D.right_end e f (by linarith) (by linarith) (-s) (by linarith) (by linarith) (by linarith)
  right_end e f h1 h2 s s1 s2 s3 := by
    rw [neg_neg]
    exact D.left_end e f (by linarith) (by linarith) (-s) (by linarith) (by linarith) (by linarith)

variable {D}

lemma flipY_lt {e f : E} : D.flipY.Lt e f ↔ D.Lt f e := by
  constructor
  · rintro ⟨s, h1, h2, h3, h4, h⟩; exact ⟨s, h3, h4, h1, h2, neg_lt_neg_iff.1 h⟩
  · rintro ⟨s, h1, h2, h3, h4, h⟩; exact ⟨s, h3, h4, h1, h2, neg_lt_neg h⟩

lemma flipX_lt {e f : E} : D.flipX.Lt e f ↔ D.Lt e f := by
  constructor
  · rintro ⟨s, h1, h2, h3, h4, h⟩
    simp only [flipX] at h1 h2 h3 h4 h
    exact ⟨-s, by linarith, by linarith, by linarith, by linarith, h⟩
  · rintro ⟨s, h1, h2, h3, h4, h⟩
    exact ⟨-s, by simp only [flipX]; linarith, by simp only [flipX]; linarith,
      by simp only [flipX]; linarith, by simp only [flipX]; linarith, by simpa only [flipX, neg_neg] using h⟩

lemma flipY_under {v : V} {f : E} : D.flipY.Under v f ↔ D.Over v f := by
  simp only [Under, Over, flipY, neg_lt_neg_iff]

lemma flipY_over {v : V} {f : E} : D.flipY.Over v f ↔ D.Under v f := by
  simp only [Under, Over, flipY, neg_lt_neg_iff]

lemma flipX_under {v : V} {f : E} : D.flipX.Under v f ↔ D.Under v f := by
  simp only [Under, flipX, neg_lt_neg_iff, neg_neg]; tauto

lemma flipX_over {v : V} {f : E} : D.flipX.Over v f ↔ D.Over v f := by
  simp only [Over, flipX, neg_lt_neg_iff, neg_neg]; tauto

/-! ### Corners -/

variable (D) in
/-- `D.Corner e f`: the edges `e`, `f` leave the same vertex to the right, `f` directly above `e`. -/
def Corner (e f : E) : Prop :=
  D.l e = D.l f ∧ D.Lt e f ∧ ∀ g, D.l g = D.l f → D.Lt e g → ¬ D.Lt g f

variable (D) in
/-- Every vertex except the leftmost one is the right end of some edge. -/
def HasLeft : Prop := ∀ v w, D.x w < D.x v → ∃ e, D.r e = v

/-- **The wedge of a corner is empty** until the first of its two edges ends. Take the leftmost vertex
`z` in the wedge; it has an edge to the left, whose other end can be neither in the wedge, nor at the apex, nor
further left. -/
lemma Corner.empty [Fintype V] (hL : D.HasLeft) {e f : E} (hc : D.Corner e f) {z : V}
    (he : D.Over z e) (hf : D.Under z f) : False := by
  classical
  -- the leftmost vertex in the wedge
  obtain ⟨z, hz, hmin⟩ := (Finset.univ.filter fun z => D.Over z e ∧ D.Under z f).exists_min_image D.x
    ⟨z, by simp [he, hf]⟩
  obtain ⟨he, hf⟩ : D.Over z e ∧ D.Under z f := by simpa using hz
  obtain ⟨hl, hlt, hno⟩ := hc
  obtain ⟨g, rfl⟩ := hL z _ hf.1
  -- `g` runs between `e` and `f`
  have hge : D.Lt e g := (gt_iff_over_r he.1 he.2.1).2 he
  have hgf : D.Lt g f := (lt_iff_under_r hf.1 hf.2.1).2 hf
  have hgr := D.x_lt g
  rcases lt_trichotomy (D.x (D.l g)) (D.x (D.l f)) with h | h | h
  · -- `g` passes the apex: it would be above and below it
    have hs1 : D.x (D.l f) < D.x (D.r g) := hf.1
    have a1 : D.Under (D.l e) g := (lt_iff_under_l (hl ▸ h) (hl ▸ hs1)).1 hge
    have a2 : D.Over (D.l f) g := (gt_iff_over_l h hs1).1 hgf
    exact (hl ▸ a1).not_over a2
  · exact hno g (D.x_inj h) hge hgf
  · have a1 : D.Over (D.l g) e := (gt_iff_over_l (hl ▸ h) (hgr.trans he.2.1)).1 hge
    have a2 : D.Under (D.l g) f := (lt_iff_under_l h (hgr.trans hf.2.1)).1 hgf
    exact absurd (hmin (D.l g) (by simp [a1, a2])) (not_le.2 hgr)

/-- **The end of the shorter lower edge sees the upper edge directly above it.** -/
lemma Corner.lowest_above [Fintype V] (hL : D.HasLeft) {e f : E} (hc : D.Corner e f)
    (hr : D.x (D.r e) < D.x (D.r f)) {g : E} (hg : D.Under (D.r e) g) : ¬ D.Lt g f := by
  intro hgf
  obtain ⟨hl, hlt, hno⟩ := id hc
  have heg : D.Lt e g := (lt_iff_under_r hg.1 hg.2.1).2 hg
  have her := D.x_lt e
  rcases lt_trichotomy (D.x (D.l g)) (D.x (D.l f)) with h | h | h
  · have a1 : D.Under (D.l e) g := (lt_iff_under_l (hl ▸ h) (her.trans hg.2.1)).1 heg
    have a2 : D.Over (D.l f) g := (gt_iff_over_l h (hl ▸ her.trans hg.2.1)).1 hgf
    exact (hl ▸ a1).not_over a2
  · exact hno g (D.x_inj h) heg hgf
  · have a1 : D.Over (D.l g) e := (gt_iff_over_l (hl ▸ h) hg.1).1 heg
    have a2 : D.Under (D.l g) f := (lt_iff_under_l h (hg.1.trans hr)).1 hgf
    exact hc.empty hL a1 a2

/-- In the same situation the lower edge is the topmost edge arriving at its right end. -/
lemma Corner.topmost [Fintype V] (hL : D.HasLeft) {e f : E} (hc : D.Corner e f)
    (hr : D.x (D.r e) < D.x (D.r f)) {g : E} (hg : D.r g = D.r e) : ¬ D.Lt e g := by
  intro heg
  obtain ⟨hl, hlt, hno⟩ := id hc
  have hfe : D.x (D.l f) < D.x (D.r e) := hl ▸ D.x_lt e
  have hgr := D.x_lt g
  have hu : D.Under (D.r e) f := (lt_iff_under_r hfe hr).1 hlt
  have hgf : D.Lt g f := (lt_iff_under_r (hg ▸ hfe) (hg ▸ hr)).2 (hg ▸ hu)
  rcases lt_trichotomy (D.x (D.l g)) (D.x (D.l f)) with h | h | h
  · have hs1 : D.x (D.l f) < D.x (D.r g) := hg ▸ hfe
    have a1 : D.Under (D.l e) g := (lt_iff_under_l (hl ▸ h) (hl ▸ hs1)).1 heg
    have a2 : D.Over (D.l f) g := (gt_iff_over_l h hs1).1 hgf
    exact (hl ▸ a1).not_over a2
  · exact hno g (D.x_inj h) heg hgf
  · have a1 : D.Over (D.l g) e := (gt_iff_over_l (hl ▸ h) (hg ▸ hgr)).1 heg
    have a2 : D.Under (D.l g) f := (lt_iff_under_l h ((hg ▸ hgr).trans hr)).1 hgf
    exact hc.empty hL a1 a2

/-! ### Counting corners -/

/-- Just to the right of `v`, all edges leaving `v` to the right are present. -/
lemma exists_common [Fintype E] (v : V) :
    ∃ s, D.x v < s ∧ ∀ e, D.l e = v → s < D.x (D.r e) := by
  classical
  by_cases hne : (Finset.univ.filter fun e => D.l e = v).Nonempty
  · obtain ⟨e, he, hmin⟩ := Finset.exists_min_image _ (fun e => D.x (D.r e)) hne
    have he : D.l e = v := by simpa using he
    obtain ⟨s, h1, h2⟩ := exists_between (he ▸ D.x_lt e)
    exact ⟨s, h1, fun f hf => h2.trans_le (hmin f (by simp [hf]))⟩
  · refine ⟨D.x v + 1, by linarith, fun e he => absurd ⟨e, by simp [he]⟩ hne⟩

/-- An edge that is not the lowest one at its left end is the upper edge of a corner. -/
lemma exists_corner [Fintype E] {f g : E} (hl : D.l g = D.l f) (hg : D.Lt g f) : ∃ e, D.Corner e f := by
  classical
  obtain ⟨s, hs, hs'⟩ := D.exists_common (D.l f)
  have key : ∀ {a b}, D.l a = D.l f → D.l b = D.l f → (D.Lt a b ↔ D.h a s < D.h b s) := by
    intro a b ha hb
    refine ⟨fun h => h.all (ha ▸ hs) (hs' _ ha) (hb ▸ hs) (hs' _ hb),
      fun h => ⟨s, ha ▸ hs, hs' _ ha, hb ▸ hs, hs' _ hb, h⟩⟩
  obtain ⟨e, he, hmax⟩ := (Finset.univ.filter fun e => D.l e = D.l f ∧ D.Lt e f).exists_max_image
    (fun e => D.h e s) ⟨g, by simp [hl, hg]⟩
  obtain ⟨he1, he2⟩ : D.l e = D.l f ∧ D.Lt e f := by simpa using he
  refine ⟨e, he1, he2, fun k hk hek hkf => ?_⟩
  exact absurd (hmax k (by simp [hk, hkf])) (not_le.2 ((key he1 hk).1 hek))

variable (D) in
/-- `f` is the upper edge of a corner. -/
def Upper (f : E) : Prop := ∃ e, D.Corner e f

variable (D) in
/-- What the vertex `p.1` sees above it (`p.2 = true`) or below it (`p.2 = false`). -/
def Sees (p : V × Bool) : Prop := if p.2 then ∃ f, D.Under p.1 f else ∃ f, D.Over p.1 f

variable (D) in
/-- `f` is the edge directly above (`b = true`) or below (`b = false`) the vertex `z`. -/
def Nearest (z : V) (f : E) (b : Bool) : Prop :=
  if b then D.Under z f ∧ ∀ g, D.Under z g → ¬ D.Lt g f else D.Over z f ∧ ∀ g, D.Over z g → ¬ D.Lt f g

lemma Nearest.unique {z : V} {f g : E} {b : Bool} (hf : D.Nearest z f b) (hg : D.Nearest z g b) : f = g := by
  by_contra hne
  cases b
  · simp only [Nearest, Bool.false_eq_true, ite_false] at hf hg
    rcases lt_or_lt hne hf.1.1 hf.1.2.1 hg.1.1 hg.1.2.1 with h | h
    · exact hf.2 g hg.1 h
    · exact hg.2 f hf.1 h
  · simp only [Nearest, ite_true] at hf hg
    rcases lt_or_lt hne hf.1.1 hf.1.2.1 hg.1.1 hg.1.2.1 with h | h
    · exact hg.2 f hf.1 h
    · exact hf.2 g hg.1 h

lemma Corner.flipY {e f : E} (h : D.Corner e f) : D.flipY.Corner f e :=
  ⟨h.1.symm, flipY_lt.2 h.2.1, fun g hg h1 h2 =>
    h.2.2 g (hg.trans h.1) (flipY_lt.1 h2) (flipY_lt.1 h1)⟩

lemma HasLeft.flipY (h : D.HasLeft) : D.flipY.HasLeft := h

/-- The two ends of a corner have different abscissae. -/
lemma Corner.ne_r {e f : E} (hc : D.Corner e f) : D.x (D.r e) ≠ D.x (D.r f) := fun h =>
  hc.2.1.ne (D.ext _ _ hc.1 (D.x_inj h))

/-- **What a corner is sent to**: the first of its two ends, and the direction in which it sees the other
edge. The two edges are determined by this pair. -/
lemma Corner.nearest [Fintype V] (hL : D.HasLeft) {e f : E} (hc : D.Corner e f) :
    (D.x (D.r e) < D.x (D.r f) ∧ D.Nearest (D.r e) f true) ∨
    (D.x (D.r f) < D.x (D.r e) ∧ D.Nearest (D.r f) e false) := by
  rcases lt_or_gt_of_ne hc.ne_r with h | h
  · refine Or.inl ⟨h, ?_⟩
    simp only [Nearest, ite_true]
    exact ⟨(lt_iff_under_r (hc.1 ▸ D.x_lt e) h).1 hc.2.1, fun g hg => hc.lowest_above hL h hg⟩
  · refine Or.inr ⟨h, ?_⟩
    simp only [Nearest, Bool.false_eq_true, ite_false]
    refine ⟨(gt_iff_over_r (hc.1.symm ▸ D.x_lt f) h).1 hc.2.1, fun g hg hlt => ?_⟩
    exact hc.flipY.lowest_above hL.flipY h (g := g) (flipY_under.2 hg) (flipY_lt.2 hlt)

open Classical in
/-- The vertex and direction assigned to an upper edge. -/
noncomputable def mid (D : Drawing V E) (f : E) : V × Bool :=
  if h : D.Upper f then
    if D.x (D.r h.choose) < D.x (D.r f) then (D.r h.choose, true) else (D.r f, false)
  else (D.r f, true)

/-- The vertex assigned to a corner, with the edge it sees. -/
lemma mid_spec [Fintype V] (hL : D.HasLeft) {f : E} (hf : D.Upper f) :
    ∃ e, D.Corner e f ∧ ((D.mid f = (D.r e, true) ∧ D.x (D.r e) < D.x (D.r f) ∧ D.Nearest (D.r e) f true) ∨
      (D.mid f = (D.r f, false) ∧ D.x (D.r f) < D.x (D.r e) ∧ D.Nearest (D.r f) e false)) := by
  refine ⟨hf.choose, hf.choose_spec, ?_⟩
  rcases hf.choose_spec.nearest hL with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨by simp [mid, hf, h], h, h'⟩
  · exact Or.inr ⟨by simp [mid, hf, h.not_gt], h, h'⟩

/-- **Different corners are sent to different pairs.** -/
lemma mid_injOn [Fintype V] (hL : D.HasLeft) {f f' : E} (hf : D.Upper f) (hf' : D.Upper f')
    (h : D.mid f = D.mid f') : f = f' := by
  obtain ⟨e, hc, H⟩ := mid_spec hL hf
  obtain ⟨e', hc', H'⟩ := mid_spec hL hf'
  rcases H with ⟨m, -, k⟩ | ⟨m, -, k⟩ <;> rcases H' with ⟨m', -, k'⟩ | ⟨m', -, k'⟩ <;>
    rw [m, m', Prod.mk.injEq] at h
  · exact k.unique (h.1 ▸ k')
  · exact absurd h.2 (by simp)
  · exact absurd h.2 (by simp)
  · have he : e = e' := k.unique (h.1 ▸ k')
    subst he
    exact D.ext _ _ (hc.1.symm.trans hc'.1) h.1

open Classical in
/-- Edges that are lowest at their left end are determined by it. -/
lemma card_lower_le [Fintype V] [Fintype E] : (Finset.univ.filter fun f => ¬ D.Upper f).card
    ≤ (Finset.univ.filter fun v => ∃ e, D.l e = v).card := by
  refine Finset.card_le_card_of_injOn D.l (fun f _ => by simp) fun f hf g hg hfg => ?_
  by_contra hne
  have hf : ¬ D.Upper f := by simpa using hf
  have hg : ¬ D.Upper g := by simpa using hg
  rcases lt_or_lt_of_l hne hfg with h | h
  · exact hg (exists_corner hfg h)
  · exact hf (exists_corner hfg.symm h)

open Classical in
lemma mid_maps [Fintype V] [Fintype E] (hL : D.HasLeft) :
    ∀ f ∈ Finset.univ.filter D.Upper, D.mid f ∈ Finset.univ.filter D.Sees := by
  intro f hf
  obtain ⟨e, -, H⟩ := mid_spec hL (by simpa using hf : D.Upper f)
  rcases H with ⟨m, -, k⟩ | ⟨m, -, k⟩
  · rw [m]; simp only [Nearest, ite_true] at k; simpa [Sees] using ⟨f, k.1⟩
  · rw [m]; simp only [Nearest, Bool.false_eq_true, ite_false] at k; simpa [Sees] using ⟨e, k.1⟩

open Classical in
lemma card_mid [Fintype V] [Fintype E] (hL : D.HasLeft) :
    ((Finset.univ.filter D.Upper).image D.mid).card = (Finset.univ.filter D.Upper).card :=
  Finset.card_image_of_injOn fun f hf g hg h => mid_injOn hL (by simpa using hf) (by simpa using hg) h

/-- **Upper bound for the number of edges**: vertices with an edge to the right, plus pairs (vertex, direction)
with something to see. -/
theorem card_edges_le [Fintype V] [Fintype E] (hL : D.HasLeft) {a b : ℕ}
    (ha : ∀ [DecidablePred fun v => ∃ e, D.l e = v], (Finset.univ.filter fun v => ∃ e, D.l e = v).card ≤ a)
    (hb : ∀ [DecidablePred D.Sees], (Finset.univ.filter D.Sees).card ≤ b) : Fintype.card E ≤ a + b := by
  classical
  refine le_trans ?_ (Nat.add_le_add ha hb)
  have h1 := D.card_lower_le
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E)) D.Upper
  have h3 := Finset.card_le_card (Finset.image_subset_iff.2 (mid_maps hL))
  rw [card_mid hL] at h3
  rw [Finset.card_univ] at h2
  omega

open Classical in
/-- **Surjectivity from the count.** If the graph has at least as many edges as there are vertices with an
edge to the right plus pairs (vertex, direction) with something to see, then every such pair comes from
a corner. -/
theorem exists_corner_of_sees [Fintype V] [Fintype E] (hL : D.HasLeft)
    (hcard : (Finset.univ.filter fun v => ∃ e, D.l e = v).card + (Finset.univ.filter D.Sees).card
      ≤ Fintype.card E) {p : V × Bool} (hp : D.Sees p) :
    ∃ f, D.Upper f ∧ D.mid f = p := by
  have h1 := D.card_lower_le
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E)) D.Upper
  rw [Finset.card_univ] at h2
  have himg : (Finset.univ.filter D.Upper).image D.mid = Finset.univ.filter D.Sees := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (mid_maps hL)) ?_
    rw [card_mid hL]
    omega
  have : p ∈ (Finset.univ.filter D.Upper).image D.mid := by rw [himg]; simpa using hp
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 this
  exact ⟨f, by simpa using hf, rfl⟩

end Drawing

end Malfatti
