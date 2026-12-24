import Modules.Cores.Jordan
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Regions bounded by polygons

* `eq_of_subset`: a set of faces inside of a region, whose boundary is on the sides of the region, is empty or the region;
* `IsRegion.inner`: a node with a face in the region is a corner or lies inside, with all its faces;
* `IsRegion.cut`: a chord cuts a region into two;
* `nested_or_disjoint`: two triangles, which together are not everything, are nested or disjoint;
* `coreNodes S`: the nodes in the region `S` that are not inside of a smaller triangle; `exists_core_face`: the face of the core at a dart between core nodes;
  `triangle_region`: a triangle of core nodes bounds a region in `S`.
-/

namespace Malfatti

namespace Cores

section Lists

variable {ι : Type*}

lemma exists_side {p : List ι} {z : ι} (h : z ∈ p) : ∃ y, (z, y) ∈ sides p := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
  cases l₁ with
  | nil => cases l₂ <;> exact ⟨_, List.mem_cons_self⟩
  | cons a l₁ =>
    change ∃ y, (z, y) ∈ arcs ((a :: l₁ ++ z :: l₂) ++ [a])
    rw [List.append_assoc, show z :: l₂ ++ [a] = z :: (l₂ ++ [a]) from rfl, arcs_append]
    cases l₂ <;> exact ⟨_, List.mem_append_right _ List.mem_cons_self⟩

lemma Simple.exists_side {p : List ι} (hp : Simple p) : ∃ d, d ∈ sides p := by
  obtain ⟨-, h3⟩ := hp
  match p, h3 with
  | a :: b :: l, _ => exact ⟨(a, b), by simp [sides, arcs]⟩

lemma mem_sides_triangle {a b c x y : ι} : (x, y) ∈ sides [a, b, c] ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) := by
  simp [sides, arcs]

lemma simple_triangle {a b c : ι} : Simple [a, b, c] ↔ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨fun h => ?_, fun h => ⟨?_, by simp⟩⟩
  · have := h.nodup; simp at this; exact ⟨this.1.1, this.2, fun e => this.1.2 e.symm⟩
  · simp [h.1, h.2.1, h.2.2.symm]

/-- Two corners of a triangle are joined by a side. -/
lemma side_of_corners {a b c x y : ι} (hx : x ∈ [a, b, c]) (hy : y ∈ [a, b, c]) (hxy : x ≠ y) :
    (x, y) ∈ sides [a, b, c] ∨ (y, x) ∈ sides [a, b, c] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  simp only [mem_sides_triangle]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all

lemma bd_triangle (a b c x y : ι) : bd [a, b, c] x y = arc a b x y + arc b c x y + arc c a x y := by
  simp [bd, chain, add_assoc]

/-- The chord `x - y` cuts the polygon `x, l₁, y, l₂` into `y, x, l₁` and `x, y, l₂`. -/
lemma bd_cut (x y : ι) (l₁ l₂ : List ι) (s t : ι) : bd (x :: l₁ ++ y :: l₂) s t = bd (y :: x :: l₁) s t + bd (x :: y :: l₂) s t := by
  have h1 : bd (x :: l₁ ++ y :: l₂) s t = chain (x :: l₁ ++ [y]) s t + chain (y :: l₂ ++ [x]) s t := by
    change chain ((x :: l₁ ++ y :: l₂) ++ [x]) s t = _
    rw [List.append_assoc, show y :: l₂ ++ [x] = y :: (l₂ ++ [x]) from rfl, chain_append]
  have h2 : bd (y :: x :: l₁) s t = arc y x s t + chain (x :: l₁ ++ [y]) s t := rfl
  have h3 : bd (x :: y :: l₂) s t = arc x y s t + chain (y :: l₂ ++ [x]) s t := rfl
  rw [h1, h2, h3, arc_rev x y]; ring

lemma mem_sides_cut {x y : ι} {l₁ l₂ : List ι} {d : ι × ι} : d ∈ sides (x :: l₁ ++ y :: l₂) ↔ d ∈ arcs (x :: l₁ ++ [y]) ∨ d ∈ arcs (y :: l₂ ++ [x]) := by
  change d ∈ arcs ((x :: l₁ ++ y :: l₂) ++ [x]) ↔ _
  rw [List.append_assoc, show y :: l₂ ++ [x] = y :: (l₂ ++ [x]) from rfl, arcs_append, List.mem_append]

lemma Simple.left {x y : ι} {l₁ l₂ : List ι} (h : Simple (x :: l₁ ++ y :: l₂)) (h1 : l₁ ≠ []) : Simple (y :: x :: l₁) := by
  refine ⟨?_, ?_⟩
  · have h' : (y :: (x :: l₁)).Perm (x :: l₁ ++ [y]) := (List.perm_append_singleton y (x :: l₁)).symm
    refine h'.nodup_iff.2 (h.nodup.sublist ?_)
    exact List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _
  · have := List.length_pos_iff.2 h1; simp; omega

lemma Simple.right {x y : ι} {l₁ l₂ : List ι} (h : Simple (x :: l₁ ++ y :: l₂)) (h2 : l₂ ≠ []) : Simple (x :: y :: l₂) := by
  refine ⟨h.nodup.sublist ?_, ?_⟩
  · rw [List.cons_append]; exact List.Sublist.cons_cons _ (List.sublist_append_right _ _)
  · have := List.length_pos_iff.2 h2; simp; omega

end Lists

namespace Surface

variable {ι : Type*} [Fintype ι] {G : Surface ι} {S T Q R : Set (ι × ι)} {p : List ι}

/-- The boundary of `S` is on the sides of `p`. -/
def OnSides (p : List ι) (S : Set (ι × ι)) : Prop := ∀ x y, (x, y) ∈ S → (y, x) ∉ S → (x, y) ∈ sides p ∨ (y, x) ∈ sides p

omit [Fintype ι] in
lemma OnSides.jump (h : OnSides p S) (x y : ι) (hxy : jump S x y ≠ 0) : (x, y) ∈ sides p ∨ (y, x) ∈ sides p := by
  rcases jump_cases S x y with h0 | h1 | h1
  · exact absurd h0 hxy
  · exact h x y (jump_eq_one.1 h1).1 (jump_eq_one.1 h1).2
  · exact (h y x (jump_eq_neg_one.1 h1).1 (jump_eq_neg_one.1 h1).2).symm

/-- **Uniqueness**: a part `Q` of `S` with boundary on the sides of the same simple polygon is empty or `S`. -/
theorem eq_of_subset (hp : Simple p) (hS : G.IsFaces S) (hQ : G.IsFaces Q) (hS' : OnSides p S) (hQ' : OnSides p Q) (hQS : Q ⊆ S) (hne : Q.Nonempty)
    (hall : S ≠ G.darts) : Q = S := by
  obtain ⟨i, hi⟩ := eq_mul_bd (jump_isFlow hS) hp hS'.jump
  obtain ⟨j, hj⟩ := eq_mul_bd (jump_isFlow hQ) hp hQ'.jump
  obtain ⟨⟨a, b⟩, hab⟩ := hp.exists_side
  have hone := bd_eq_one hp hab
  have hi1 : Surface.jump S a b = i := by rw [hi, hone, mul_one]
  have hj1 : Surface.jump Q a b = j := by rw [hj, hone, mul_one]
  have hi0 : i ≠ 0 := by
    rintro rfl
    rcases jump_eq_zero_imp hS (fun x y => by rw [hi, zero_mul]) with e | e
    · subst e; exact (Set.subset_empty_iff.1 hQS ▸ hne).ne_empty rfl
    · exact hall e
  have hj0 : j ≠ 0 := by
    rintro rfl
    rcases jump_eq_zero_imp hQ (fun x y => by rw [hj, zero_mul]) with e | e
    · subst e; exact hne.ne_empty rfl
    · subst e; exact hall (Set.Subset.antisymm (fun d hd => hS.adj hd) hQS)
  by_cases hij : j = i
  · subst hij
    exact eq_of_jump_eq hQ hS (fun x y => by rw [hi, hj]) (by rw [hj1]; exact hj0)
  · exfalso
    have hij' : j = -i := by
      have h1 := jump_cases S a b; have h2 := jump_cases Q a b
      rw [hi1] at h1; rw [hj1] at h2; omega
    have hd : S ⊆ G.darts := fun d hd => hS.adj hd
    have := eq_of_jump_eq hQ (isFaces_darts.diff hS) (fun x y => by rw [jump_diff hd, jump_darts, hi, hj, hij']; ring) (by rw [hj1]; exact hj0)
    obtain ⟨d, hd⟩ := hne
    have h2 := hd
    rw [this] at h2
    exact h2.2 (hQS hd)

namespace IsRegion

lemma mem_sides (h : G.IsRegion p S) (hp : Simple p) {x y : ι} : (x, y) ∈ sides p ↔ (x, y) ∈ S ∧ (y, x) ∉ S := by
  rw [← bd_eq_one_iff hp, ← h.jump, jump_eq_one]

lemma onSides (h : G.IsRegion p S) (hp : Simple p) : OnSides p S := fun _ _ h1 h2 => Or.inl ((h.mem_sides hp).2 ⟨h1, h2⟩)

lemma onSides_compl (h : G.IsRegion p S) (hp : Simple p) : OnSides p (G.darts \ S) := fun x y h1 h2 => by
  have ha : G.Adj y x := G.symm h1.1
  exact Or.inr ((h.mem_sides hp).2 ⟨by by_contra h3; exact h2 ⟨ha, h3⟩, h1.2⟩)

lemma subset_darts (h : G.IsRegion p S) : S ⊆ G.darts := fun _ hd => h.faces.adj hd

lemma ne_darts (h : G.IsRegion p S) (hp : Simple p) : S ≠ G.darts := by
  rintro rfl
  obtain ⟨d, hd⟩ := hp.exists_side
  have := (h.mem_sides hp).1 hd
  exact this.2 (G.symm this.1)

lemma nonempty (h : G.IsRegion p S) (hp : Simple p) : S.Nonempty := by
  obtain ⟨d, hd⟩ := hp.exists_side
  exact ⟨d, ((h.mem_sides hp).1 hd).1⟩

lemma unique (hS : G.IsRegion p S) (hT : G.IsRegion p T) (hp : Simple p) : S = T := by
  obtain ⟨d, hd⟩ := hp.exists_side
  exact eq_of_jump_eq hS.faces hT.faces (fun x y => by rw [hS.jump, hT.jump]) (a := d.1) (b := d.2) (by rw [hS.jump, bd_eq_one hp hd]; exact one_ne_zero)

lemma rotate {a : ι} {l : List ι} (h : G.IsRegion (a :: l) S) : G.IsRegion (l ++ [a]) S := ⟨h.faces, fun x y => by rw [h.jump, bd_rotate]⟩

lemma of_sides (hS : G.IsFaces S) (hp : Simple p) (h : ∀ x y, (x, y) ∈ sides p ↔ (x, y) ∈ S ∧ (y, x) ∉ S) : G.IsRegion p S := by
  refine ⟨hS, fun x y => ?_⟩
  by_cases h1 : (x, y) ∈ sides p
  · rw [bd_eq_one hp h1, jump_eq_one, ← h]; exact h1
  · by_cases h2 : (y, x) ∈ sides p
    · rw [bd_swap, bd_eq_one hp h2, jump_eq_neg_one, ← h]; exact h2
    · have : bd p x y = 0 := by by_contra h'; exact (bd_ne_zero h').elim h1 h2
      rw [this, jump_eq_zero]
      rw [h] at h1 h2; tauto

/-- A node that is not a corner has all its faces in the region, or none. -/
lemma inner (h : G.IsRegion p S) {z y : ι} (hz : z ∉ p) (hy : (z, y) ∈ S ∨ (y, z) ∈ S) : G.Inner S z := by
  have h0 : ∀ v, ((z, v) ∈ S ↔ (v, z) ∈ S) := fun v => by
    rw [← jump_eq_zero, h.jump]
    by_contra h'
    exact (bd_ne_zero h').elim (fun h => hz (mem_of_mem_sides h).1) fun h => hz (mem_of_mem_sides h).2
  have hy' : (z, y) ∈ S := hy.elim id fun h => (h0 y).2 h
  intro v hv
  have := neighbours (T := fun v => (z, v) ∈ S) (fun v hv => ?_) (h.faces.adj hy') hv hy'
  · exact ⟨this, (h0 v).1 this⟩
  · rw [h0 (G.third z v), ← h.faces.next_iff (G.adj_third' hv), G.third_third' hv]

lemma not_inner (h : G.IsRegion p S) (hp : Simple p) {z : ι} (hz : z ∈ p) : ¬ G.Inner S z := by
  intro hi
  obtain ⟨y, hy⟩ := exists_side hz
  have := (h.mem_sides hp).1 hy
  exact this.2 (hi y (h.faces.adj this.1)).2

lemma mem_or_inner (h : G.IsRegion p S) {z y : ι} (hy : (z, y) ∈ S ∨ (y, z) ∈ S) : z ∈ p ∨ G.Inner S z := by
  by_cases hz : z ∈ p
  · exact Or.inl hz
  · exact Or.inr (h.inner hz hy)

/-- If no side of `T` is strictly inside of `S`, and the regions have a face in common, then `S ⊆ T`. -/
lemma subset_of_sides {q : List ι} (hS : G.IsRegion p S) (hp : Simple p) (hT : G.IsRegion q T) (hq : Simple q)
    (h : ∀ x y, (x, y) ∈ sides q → ¬ ((x, y) ∈ S ∧ (y, x) ∈ S)) (hne : (S ∩ T).Nonempty) : S ⊆ T := by
  have := eq_of_subset hp hS.faces (hS.faces.inter hT.faces) (hS.onSides hp) (fun x y h1 h2 => ?_) Set.inter_subset_left hne (hS.ne_darts hp)
  · rw [← this]; exact Set.inter_subset_right
  · by_cases h3 : (y, x) ∈ S
    · exact absurd ⟨h1.1, h3⟩ (h x y ((hT.mem_sides hq).2 ⟨h1.2, fun h4 => h2 ⟨h3, h4⟩⟩))
    · exact hS.onSides hp x y h1.1 h3

/-- **Cutting along a chord.** -/
theorem cut {x y : ι} {l₁ l₂ : List ι} (hS : G.IsRegion (x :: l₁ ++ y :: l₂) S) (hp : Simple (x :: l₁ ++ y :: l₂)) (h1 : l₁ ≠ [])
    (hxy : (x, y) ∈ S) (hyx : (y, x) ∈ S) : ∃ L ⊆ S, G.IsRegion (y :: x :: l₁) L ∧ G.IsRegion (x :: y :: l₂) (S \ L) := by
  have hl := hp.left h1
  have hsub : ∀ d, d ∈ sides (y :: x :: l₁) → d = (y, x) ∨ d ∈ sides (x :: l₁ ++ y :: l₂) := by
    intro d hd
    rcases List.mem_cons.1 (show d ∈ (y, x) :: arcs (x :: l₁ ++ [y]) from hd) with h | h
    · exact Or.inl h
    · exact Or.inr (mem_sides_cut.2 (Or.inl h))
  obtain ⟨L, hL⟩ := exists_region hl fun s t hst => by
    rcases hsub _ hst with h | h
    · rw [Prod.mk.injEq] at h; rw [h.1, h.2]; exact hS.faces.adj hyx
    · exact hS.faces.adj ((hS.mem_sides hp).1 h).1
  have hfirst : ∃ z, (x, z) ∈ sides (x :: l₁ ++ y :: l₂) ∧ (x, z) ∈ sides (y :: x :: l₁) := by
    match l₁, h1 with
    | z :: l, _ => exact ⟨z, by simp [sides, arcs], by simp [sides, arcs]⟩
  have hfin : G.darts \ S = G.darts \ (S ∪ L) := by
    refine (eq_of_subset hp (isFaces_darts.diff hS.faces) (isFaces_darts.diff (hS.faces.union hL.faces)) (hS.onSides_compl hp) ?_
      (Set.sdiff_subset_sdiff_right Set.subset_union_left) ?_ ?_).symm
    · intro s t h1 h2
      have ha : G.Adj t s := G.symm h1.1
      have h3 : (t, s) ∈ S ∪ L := by by_contra h3; exact h2 ⟨ha, h3⟩
      by_cases h4 : (t, s) ∈ S
      · exact Or.inr ((hS.mem_sides hp).2 ⟨h4, fun h => h1.2 (Or.inl h)⟩)
      · have h5 := (hL.mem_sides hl).2 ⟨h3.resolve_left h4, fun h => h1.2 (Or.inr h)⟩
        rcases hsub _ h5 with h | h
        · rw [h] at h4; exact absurd hyx h4
        · exact Or.inr h
    · obtain ⟨z, hz1, hz2⟩ := hfirst
      have a1 := (hS.mem_sides hp).1 hz1
      have a2 := (hL.mem_sides hl).1 hz2
      exact ⟨(z, x), G.symm (hS.faces.adj a1.1), fun h => h.elim a1.2 a2.2⟩
    · intro h
      have : (x, y) ∈ G.darts \ S := by rw [h]; exact hS.faces.adj hxy
      exact this.2 hxy
  have hLS : L ⊆ S := by
    intro d hd
    by_contra h
    have h2 : d ∈ G.darts \ S := ⟨hL.faces.adj hd, h⟩
    rw [hfin] at h2
    exact h2.2 (Or.inr hd)
  refine ⟨L, hLS, hL, hS.faces.diff hL.faces, fun s t => ?_⟩
  rw [jump_diff hLS, hS.jump, hL.jump, bd_cut]; ring

end IsRegion

/-! ### Triangles -/

/-- The region of a single face. -/
lemma exists_face {a b : ι} (h : G.Adj a b) :
    Simple [a, b, G.third a b] ∧ G.IsRegion [a, b, G.third a b] {(a, b), (b, G.third a b), (G.third a b, a)} := by
  have h1 := G.ne h
  have h2 := G.ne (G.adj_third h)
  have h3 := G.ne (G.adj_third' h)
  have hs := simple_triangle.2 ⟨h1, h2, h3⟩
  refine ⟨hs, IsRegion.of_sides ⟨?_, ?_⟩ hs ?_⟩
  · intro u v huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, G.adj_third h, G.adj_third' h]
  · intro u v huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv ⊢
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · simp [G.third_third h]
    · simp [G.third_third' h]
  · intro x y
    simp only [mem_sides_triangle, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp [h1.symm, h2, h1, h3.symm]
      · simp [h1.symm, h2, h3, h2.symm]
      · simp [h3, h1, h2.symm, h3.symm]
    · exact fun h => h.1

/-- **Triangles are nested or disjoint**, if they do not cover everything together. -/
theorem nested_or_disjoint {a b c d e f : ι} (hS : G.IsRegion [a, b, c] S) (hp : Simple [a, b, c]) (hT : G.IsRegion [d, e, f] T) (hq : Simple [d, e, f])
    (hall : S ∪ T ≠ G.darts) (hne : (S ∩ T).Nonempty) : S ⊆ T ∨ T ⊆ S := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2⟩ := hc
  -- a corner of one triangle is strictly inside of the other one
  have key : ∀ {a b c d e f : ι} {S T : Set (ι × ι)}, G.IsRegion [a, b, c] S → Simple [a, b, c] → G.IsRegion [d, e, f] T → Simple [d, e, f] →
      (S ∩ T).Nonempty → ¬ S ⊆ T → ∃ n ∈ [d, e, f], G.Inner S n := by
    intro a b c d e f S T hS hp hT hq hne h
    by_contra hc
    push Not at hc
    refine h (hS.subset_of_sides hp hT hq (fun x y hxy hin => ?_) hne)
    have hx := (hS.mem_or_inner (Or.inl hin.1)).resolve_right (hc x (mem_of_mem_sides hxy).1)
    have hy := (hS.mem_or_inner (Or.inl hin.2)).resolve_right (hc y (mem_of_mem_sides hxy).2)
    rcases side_of_corners hx hy (G.ne (hS.faces.adj hin.1)) with h' | h'
    · exact ((hS.mem_sides hp).1 h').2 hin.2
    · exact ((hS.mem_sides hp).1 h').2 hin.1
  obtain ⟨n', hn'1, hn'2⟩ := key hS hp hT hq hne c1
  obtain ⟨n, hn1, hn2⟩ := key hT hq hS hp (by rwa [Set.inter_comm]) c2
  have hU := hS.faces.union hT.faces
  -- the boundary of the union has two corners of the first triangle only
  have hb : ∀ x y, (x, y) ∈ S ∪ T → (y, x) ∉ S ∪ T → (x ∈ [a, b, c] ∧ x ≠ n) ∧ (y ∈ [a, b, c] ∧ y ≠ n) := by
    intro x y h1 h2
    have ha : G.Adj x y := hU.adj h1
    have hxn : x ≠ n := by rintro rfl; exact h2 (Or.inr (hn2 y ha).2)
    have hyn : y ≠ n := by rintro rfl; exact h2 (Or.inr (hn2 x (G.symm ha)).1)
    have hxn' : x ≠ n' := by rintro rfl; exact h2 (Or.inl (hn'2 y ha).2)
    have hyn' : y ≠ n' := by rintro rfl; exact h2 (Or.inl (hn'2 x (G.symm ha)).1)
    have hcor : ∀ z ∈ [d, e, f], z ≠ n' → ¬ G.Inner S z → z ∈ [a, b, c] := by
      intro z hz hzn hzi
      have hadj : G.Adj n' z := by
        rcases side_of_corners hz hn'1 hzn with h | h
        · exact G.symm (hT.faces.adj ((hT.mem_sides hq).1 h).1)
        · exact hT.faces.adj ((hT.mem_sides hq).1 h).1
      exact (hS.mem_or_inner (Or.inl (hn'2 z hadj).2)).resolve_right hzi
    have hyx : (y, x) ∉ S := fun h => h2 (Or.inl h)
    rcases h1 with h1 | h1
    · have := mem_of_mem_sides ((hS.mem_sides hp).2 ⟨h1, hyx⟩)
      exact ⟨⟨this.1, hxn⟩, this.2, hyn⟩
    · have := mem_of_mem_sides ((hT.mem_sides hq).2 ⟨h1, fun h => h2 (Or.inr h)⟩)
      exact ⟨⟨hcor x this.1 hxn' fun h => hyx (h y ha).2, hxn⟩, hcor y this.2 hyn' fun h => hyx (h x (G.symm ha)).1, hyn⟩
  obtain ⟨s, t, hst, hcov⟩ : ∃ s t, s ≠ t ∧ ∀ x ∈ [a, b, c], x ≠ n → x = s ∨ x = t := by
    obtain ⟨n1, n2, n3⟩ := simple_triangle.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn1 ⊢
    rcases hn1 with rfl | rfl | rfl
    · exact ⟨b, c, n2, by tauto⟩
    · exact ⟨a, c, n3.symm, by tauto⟩
    · exact ⟨a, b, n1, by tauto⟩
  have hz := eq_zero_of_path (jump_isFlow hU) (l := [s, t]) (by simp [hst]) fun x y hxy => by
    have hxy' : ((x ∈ [a, b, c] ∧ x ≠ n) ∧ (y ∈ [a, b, c] ∧ y ≠ n)) := by
      rcases jump_cases (S ∪ T) x y with h0 | h1 | h1
      · exact absurd h0 hxy
      · exact hb x y (jump_eq_one.1 h1).1 (jump_eq_one.1 h1).2
      · exact (hb y x (jump_eq_neg_one.1 h1).1 (jump_eq_neg_one.1 h1).2).symm
    have hne := G.ne (jump_ne_zero hU hxy)
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rcases hcov x hxy'.1.1 hxy'.1.2 with rfl | rfl <;> rcases hcov y hxy'.2.1 hxy'.2.2 with rfl | rfl <;> simp_all
  rcases jump_eq_zero_imp hU hz with e | e
  · obtain ⟨d, hd⟩ := hne
    have : d ∈ S ∪ T := Or.inl hd.1
    rw [e] at this; exact this
  · exact hall e

/-! ### Core nodes and core faces -/

/-- A triangle in `S`, smaller than `S`. -/
structure SubTriangle (G : Surface ι) (S : Set (ι × ι)) (a b c : ι) (R : Set (ι × ι)) : Prop where
  simple : Simple [a, b, c]
  region : G.IsRegion [a, b, c] R
  subset : R ⊆ S
  ne : R ≠ S

lemma SubTriangle.rotate {a b c : ι} (h : G.SubTriangle S a b c R) : G.SubTriangle S b c a R := ⟨h.simple.rotate, h.region.rotate, h.subset, h.ne⟩

/-- The nodes with a face in `S` that are not strictly inside of a smaller triangle. -/
def coreNodes (G : Surface ι) (S : Set (ι × ι)) : Set ι := {z | (∃ y, (z, y) ∈ S) ∧ ∀ a b c R, G.SubTriangle S a b c R → ¬ G.Inner R z}

lemma corner_mem_coreNodes (hS : G.IsRegion p S) (hp : Simple p) {z : ι} (hz : z ∈ p) : z ∈ G.coreNodes S := by
  obtain ⟨y, hy⟩ := exists_side hz
  exact ⟨⟨y, ((hS.mem_sides hp).1 hy).1⟩, fun a b c R hR hi => hS.not_inner hp hz (hi.mono hR.subset)⟩

/-- A core node with a face in a smaller triangle is a corner of it. -/
lemma SubTriangle.corner {a b c z y : ι} (hR : G.SubTriangle S a b c R) (hz : z ∈ G.coreNodes S) (h : (z, y) ∈ R ∨ (y, z) ∈ R) : z ∈ [a, b, c] :=
  (hR.region.mem_or_inner h).resolve_right (hz.2 a b c R hR)

/-- A dart between core nodes in a smaller triangle is a side of it. -/
lemma SubTriangle.side {a b c x y : ι} (hR : G.SubTriangle S a b c R) (hx : x ∈ G.coreNodes S) (hy : y ∈ G.coreNodes S) (h : (x, y) ∈ R) :
    (x, y) ∈ sides [a, b, c] := by
  refine (side_of_corners (hR.corner hx (Or.inl h)) (hR.corner hy (Or.inr h)) (G.ne (hR.region.faces.adj h))).resolve_right fun h' => ?_
  exact ((hR.region.mem_sides hR.simple).1 h').2 h

/-- **The face of the core at a dart between core nodes**: the largest smaller triangle that contains it. Its third corner is a core node. -/
theorem exists_core_face (hall : S ≠ G.darts) (hsub : S ⊆ G.darts) {a b : ι} (ha : a ∈ G.coreNodes S) (hb : b ∈ G.coreNodes S)
    (hab : ∃ x y z R, G.SubTriangle S x y z R ∧ (a, b) ∈ R) : ∃ w ∈ G.coreNodes S, ∃ R, G.SubTriangle S a b w R := by
  obtain ⟨M, hM⟩ := (Set.toFinite {R | (∃ x y z, G.SubTriangle S x y z R) ∧ (a, b) ∈ R}).exists_maximal (by
    obtain ⟨x, y, z, R, hR, h⟩ := hab; exact ⟨R, ⟨x, y, z, hR⟩, h⟩)
  obtain ⟨⟨⟨x, y, z, hR⟩, hab⟩, hmax⟩ := hM
  obtain ⟨w, hw⟩ : ∃ w, G.SubTriangle S a b w M := by
    rcases mem_sides_triangle.1 (hR.side ha hb hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, hR⟩
    · exact ⟨x, hR.rotate⟩
    · exact ⟨y, hR.rotate.rotate⟩
  have hwa := (hw.region.mem_sides hw.simple).1 (mem_sides_triangle.2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  refine ⟨w, ⟨⟨a, hw.subset hwa.1⟩, fun u v t R hR hi => ?_⟩, M, hw⟩
  have hin := hi a (hw.region.faces.adj hwa.1)
  rcases nested_or_disjoint hR.region hR.simple hw.region hw.simple (fun h => hall (Set.Subset.antisymm hsub (h ▸ Set.union_subset hR.subset hw.subset)))
    ⟨_, hin.1, hwa.1⟩ with h | h
  · exact hwa.2 (h hin.2)
  · exact hwa.2 (hmax ⟨⟨u, v, t, hR⟩, h hab⟩ h hin.2)

/-- Three core nodes that touch each other bound a region in `S`, on one of the two sides. -/
theorem triangle_region (hS : G.IsRegion p S) (hp : Simple p) (h3 : p.length = 3) {x y z : ι} (hx : x ∈ G.coreNodes S) (hy : y ∈ G.coreNodes S) (hz : z ∈ G.coreNodes S)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : (∃ R ⊆ S, G.IsRegion [x, y, z] R) ∨ ∃ R ⊆ S, G.IsRegion [y, x, z] R := by
  have hs : Simple [x, y, z] := simple_triangle.2 ⟨G.ne hxy, G.ne hyz, G.ne hzx⟩
  obtain ⟨R, hR⟩ := exists_region hs fun s t hst => by
    rcases mem_sides_triangle.1 hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hcore : ∀ s ∈ [x, y, z], s ∈ G.coreNodes S := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  match p, h3 with
  | [a, b, c], _ =>
  have hout : ∀ s t, s ∈ [x, y, z] → t ∈ [x, y, z] → G.Adj s t → (s, t) ∉ S → (t, s) ∈ S := by
    intro s t hs ht ha h
    have cor : ∀ s ∈ [x, y, z], ∀ t, G.Adj s t → ((s, t) ∉ S ∨ (t, s) ∉ S) → s ∈ [a, b, c] := by
      intro s hs t ha h
      obtain ⟨u, hu⟩ := (hcore s hs).1
      exact (hS.mem_or_inner (Or.inl hu)).resolve_right fun hi => h.elim (fun h => h (hi t ha).1) fun h => h (hi t ha).2
    rcases side_of_corners (cor s hs t ha (Or.inl h)) (cor t ht s (G.symm ha) (Or.inr h)) (G.ne ha) with h' | h'
    · exact absurd ((hS.mem_sides hp).1 h').1 h
    · exact ((hS.mem_sides hp).1 h').1
  by_cases hsub : R ⊆ S
  · exact Or.inl ⟨R, hsub, hR⟩
  · refine Or.inr ⟨G.darts \ R, ?_, isFaces_darts.diff hR.faces, fun s t => ?_⟩
    · have hQ : R \ S = G.darts \ S := by
        refine eq_of_subset hp (isFaces_darts.diff hS.faces) (hR.faces.diff hS.faces) (hS.onSides_compl hp) (fun s t h1 h2 => ?_)
          (Set.sdiff_subset_sdiff_left hR.subset_darts) (Set.sdiff_nonempty.2 hsub) (fun h => ?_)
        · have h4 : (t, s) ∈ S := by
            by_contra h4
            have h5 : (t, s) ∉ R := fun h5 => h2 ⟨h5, h4⟩
            have h6 := mem_of_mem_sides ((hR.mem_sides hs).2 ⟨h1.1, h5⟩)
            exact h4 (hout s t h6.1 h6.2 (hR.faces.adj h1.1) h1.2)
          exact Or.inr ((hS.mem_sides hp).2 ⟨h4, h1.2⟩)
        · obtain ⟨d, hd⟩ := hS.nonempty hp
          have : d ∈ G.darts \ S := by rw [h]; exact hS.subset_darts hd
          exact this.2 hd
      intro d hd
      by_contra h
      have : d ∈ G.darts \ S := ⟨hd.1, h⟩
      rw [← hQ] at this
      exact hd.2 this.1
    · rw [jump_diff hR.subset_darts, jump_darts, hR.jump, bd_triangle, bd_triangle, arc_rev x y, arc_rev z x, arc_rev y z]; ring

end Surface

end Cores

end Malfatti
