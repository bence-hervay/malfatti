import Modules.Cores.Regions

/-!
# Cutting a region into polygons with named corners

The invariant of the search. The nodes found so far have names `0, …, n - 1`, and a region `S` is cut into polygons (`Dissection`): their regions are disjoint and cover `S`, no named
node lies strictly inside of one, and no edge in the list `E` runs through one. The two moves of the search keep this:

* `Dissection.insert`: the face on a side of a polygon has a new node;
* `Dissection.chord`: a polygon is cut along an edge between two of its corners.

`Dissection.common_neighbour` is what allows the search to refuse a corner: a common neighbour of the two nodes of a new edge is the third node of a face on one of its two sides.
-/

namespace Malfatti

namespace Cores

section Lists

variable {ι κ : Type*}

lemma arcs_map (f : ι → κ) (l : List ι) : arcs (l.map f) = (arcs l).map (Prod.map f f) := by
  induction l using arcs.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b l ih => simp only [List.map_cons, arcs, Prod.map_apply] at ih ⊢; rw [ih]

lemma sides_map (f : ι → κ) (l : List ι) : sides (l.map f) = (sides l).map (Prod.map f f) := by
  cases l with
  | nil => rfl
  | cons a l => rw [sides, ← arcs_map]; simp [sides]

lemma Simple.map {f : ι → κ} {l : List ι} (h : Simple l) (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : Simple (l.map f) :=
  ⟨h.nodup.map_on hf, by rw [List.length_map]; exact h.three⟩

lemma mem_sides_of_map {f : ι → κ} {l : List ι} (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) {x y : ι} (hx : x ∈ l) (hy : y ∈ l)
    (h : (f x, f y) ∈ sides (l.map f)) : (x, y) ∈ sides l := by
  rw [sides_map, List.mem_map] at h
  obtain ⟨⟨u, v⟩, huv, e⟩ := h
  simp only [Prod.map_apply, Prod.mk.injEq] at e
  have := mem_of_mem_sides huv
  rw [← hf u this.1 x hx e.1, ← hf v this.2 y hy e.2]; exact huv

/-- The corner after the second one. -/
lemma after_second {a b w : ι} {l : List ι} (h : (a :: b :: l).Nodup) (hw : (b, w) ∈ sides (a :: b :: l)) : (l ++ [a]).head? = some w := by
  have h1 : (b, w) ∈ (a, b) :: arcs (b :: (l ++ [a])) := hw
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  rcases List.mem_cons.1 h1 with h2 | h2
  · simp only [Prod.mk.injEq] at h2; exact absurd h2.1.symm h.1.1
  · cases l with
    | nil =>
      have : w = a := by simpa [arcs] using h2
      simp [this]
    | cons c l =>
      rcases List.mem_cons.1 (show (b, w) ∈ (b, c) :: arcs (c :: (l ++ [a])) from h2) with h3 | h3
      · simp only [Prod.mk.injEq, true_and] at h3; simp [h3]
      · have := (mem_of_mem_arcs h3).1
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
        have h4 := h.2.1; simp only [List.mem_cons, not_or] at h4
        rcases this with e | e | e
        · exact absurd e h4.1
        · exact absurd e h4.2
        · exact absurd e.symm h.1.1

/-- The corner before the first one is the last one. -/
lemma before_first {a w : ι} {l₁ l₂ : List ι} (h : (a :: l₁ ++ w :: l₂).Nodup) (hw : (w, a) ∈ sides (a :: l₁ ++ w :: l₂)) : l₂ = [] := by
  rw [mem_sides_cut] at hw
  have hd := h
  rw [List.cons_append, List.nodup_cons, List.nodup_append] at hd
  obtain ⟨ha, h1, h2, h3⟩ := hd
  simp only [List.mem_append, List.mem_cons, not_or] at ha
  rcases hw with hw | hw
  · have := (mem_of_mem_arcs hw).2
    simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h4 | h4
    · exact absurd h4 ha.1
    · exact absurd h4 ha.2.1
  · cases l₂ with
    | nil => rfl
    | cons c l =>
      exfalso
      have hc := (List.nodup_cons.1 h2).1
      rcases List.mem_cons.1 (show (w, a) ∈ (w, c) :: arcs (c :: l ++ [a]) from hw) with h4 | h4
      · simp only [Prod.mk.injEq, true_and] at h4; exact ha.2.2 (h4 ▸ List.mem_cons_self)
      · have := (mem_of_mem_arcs h4).1
        rcases List.mem_append.1 this with h5 | h5
        · exact hc h5
        · exact ha.2.1 (List.mem_singleton.1 h5).symm

lemma bd_insert (a b w : ι) (l : List ι) (x y : ι) : bd (a :: w :: b :: l) x y = bd (a :: b :: l) x y - bd [a, b, w] x y := by
  have h1 : bd (a :: w :: b :: l) x y = arc a w x y + (arc w b x y + chain (b :: l ++ [a]) x y) := rfl
  have h2 : bd (a :: b :: l) x y = arc a b x y + chain (b :: l ++ [a]) x y := rfl
  rw [h1, h2, bd_triangle, arc_rev a w, arc_rev w b]; ring

end Lists

open Surface

variable {ι : Type*} [Fintype ι]

/-- The nodes `x`, `y` are joined by an edge in the list, or both are outer nodes. -/
def Joined (E : List (ℕ × ℕ)) (x y : ℕ) : Prop := (x, y) ∈ E ∨ (y, x) ∈ E ∨ (x < 3 ∧ y < 3 ∧ x ≠ y)

lemma Joined.symm {E : List (ℕ × ℕ)} {x y : ℕ} (h : Joined E x y) : Joined E y x := by
  rcases h with h | h | h
  exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩)]

lemma Joined.mono {E E' : List (ℕ × ℕ)} (h : E ⊆ E') {x y : ℕ} (hj : Joined E x y) : Joined E' x y := hj.imp (@h _) (Or.imp_left (@h _))

/-- The polygon `P` with the region `R`, as a part of a dissection of `S`. At the start, with the three outer nodes only, `S` itself is the only part. -/
structure Piece (G : Surface ι) (S : Set (ι × ι)) (f : ℕ → ι) (n : ℕ) (E : List (ℕ × ℕ)) (P : List ℕ) (R : Set (ι × ι)) : Prop where
  simple : Simple P
  lt : ∀ a ∈ P, a < n
  region : G.IsRegion (P.map f) R
  subset : R ⊆ S
  ne : 3 < n → R ≠ S
  node : ∀ a < n, ¬ G.Inner R (f a)
  edge : ∀ e ∈ E, ¬ ((f e.1, f e.2) ∈ R ∧ (f e.2, f e.1) ∈ R)
  side : ∀ x y, (x, y) ∈ sides P → Joined E x y

/-- The region `S` with the outer nodes `f 0`, `f 1`, `f 2` is cut into the polygons in the list `Q`, which is given with their regions. -/
structure Dissection (G : Surface ι) (S : Set (ι × ι)) (f : ℕ → ι) (n : ℕ) (E : List (ℕ × ℕ)) (Q : List (List ℕ × Set (ι × ι))) : Prop where
  region : G.IsRegion [f 0, f 1, f 2] S
  simple : Simple [f 0, f 1, f 2]
  three : 3 ≤ n
  inj : ∀ a < n, ∀ b < n, f a = f b → a = b
  core : ∀ a < n, f a ∈ G.coreNodes S
  edge_lt : ∀ e ∈ E, e.1 < n ∧ e.2 < n
  edge_adj : ∀ e ∈ E, G.Adj (f e.1) (f e.2)
  piece : ∀ q ∈ Q, Piece G S f n E q.1 q.2
  disj : Q.Pairwise fun q q' => Disjoint q.2 q'.2
  cover : ∀ d ∈ S, ∃ q ∈ Q, d ∈ q.2

namespace Dissection

variable {G : Surface ι} {S R : Set (ι × ι)} {f : ℕ → ι} {n : ℕ} {E : List (ℕ × ℕ)} {P : List ℕ} {Q Q' : List (List ℕ × Set (ι × ι))}

lemma perm (D : Dissection G S f n E Q) (h : Q.Perm Q') : Dissection G S f n E Q' :=
  { D with
    piece := fun q hq => D.piece q (h.mem_iff.2 hq)
    disj := (h.pairwise_iff fun h => h.symm).1 D.disj
    cover := fun d hd => by obtain ⟨q, hq, h'⟩ := D.cover d hd; exact ⟨q, h.mem_iff.1 hq, h'⟩ }

/-- Another first corner of the first polygon. -/
lemma rotate {a : ℕ} {l : List ℕ} (D : Dissection G S f n E ((a :: l, R) :: Q)) : Dissection G S f n E ((l ++ [a], R) :: Q) :=
  { D with
    piece := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · have h := D.piece _ List.mem_cons_self
        exact { h with
          simple := h.simple.rotate
          lt := fun x hx => h.lt x (by simp at hx ⊢; tauto)
          region := by have := h.region; simp only [List.map_cons, List.map_append, List.map_nil] at this ⊢; exact this.rotate
          side := fun x y hxy => h.side x y ((mem_sides_rotate a l _).1 hxy) }
      · exact D.piece q (List.mem_cons_of_mem _ hq)
    disj := by have := D.disj; rw [List.pairwise_cons] at this ⊢; exact this
    cover := fun d hd => by
      obtain ⟨q, hq, h⟩ := D.cover d hd
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨_, List.mem_cons_self, h⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩ }

omit [Fintype ι] in
lemma outer_mem {a : ℕ} (h : a < 3) : f a ∈ [f 0, f 1, f 2] := by
  interval_cases a <;> simp

/-- Joined nodes touch each other, and the edge does not run through a polygon. -/
lemma joined (D : Dissection G S f n E Q) {x y : ℕ} (h : Joined E x y) :
    x < n ∧ y < n ∧ G.Adj (f x) (f y) ∧ ∀ q ∈ Q, ¬ ((f x, f y) ∈ q.2 ∧ (f y, f x) ∈ q.2) := by
  have h3 := D.three
  rcases h with h | h | ⟨hx, hy, hxy⟩
  · exact ⟨(D.edge_lt _ h).1, (D.edge_lt _ h).2, D.edge_adj _ h, fun q hq => (D.piece q hq).edge _ h⟩
  · exact ⟨(D.edge_lt _ h).2, (D.edge_lt _ h).1, G.symm (D.edge_adj _ h), fun q hq h' => (D.piece q hq).edge _ h h'.symm⟩
  · have hne : f x ≠ f y := fun e => hxy (D.inj x (by omega) y (by omega) e)
    have key : G.Adj (f x) (f y) ∧ ¬ ((f x, f y) ∈ S ∧ (f y, f x) ∈ S) := by
      rcases side_of_corners (outer_mem hx) (outer_mem hy) hne with h | h
      · have := (D.region.mem_sides D.simple).1 h; exact ⟨D.region.faces.adj this.1, fun h' => this.2 h'.2⟩
      · have := (D.region.mem_sides D.simple).1 h; exact ⟨G.symm (D.region.faces.adj this.1), fun h' => this.2 h'.1⟩
    exact ⟨by omega, by omega, key.1, fun q hq h => key.2 ⟨(D.piece q hq).subset h.1, (D.piece q hq).subset h.2⟩⟩

lemma injOn (D : Dissection G S f n E Q) {q : List ℕ × Set (ι × ι)} (hq : q ∈ Q) : ∀ a ∈ q.1, ∀ b ∈ q.1, f a = f b → a = b :=
  fun a ha b hb => D.inj a ((D.piece q hq).lt a ha) b ((D.piece q hq).lt b hb)

lemma simple_map (D : Dissection G S f n E Q) {q : List ℕ × Set (ι × ι)} (hq : q ∈ Q) : Simple (q.1.map f) := (D.piece q hq).simple.map (D.injOn hq)

/-- The dart of a side belongs to the region, the reversed one does not. -/
lemma of_side (D : Dissection G S f n E Q) {q : List ℕ × Set (ι × ι)} (hq : q ∈ Q) {x y : ℕ} (h : (x, y) ∈ sides q.1) :
    (f x, f y) ∈ q.2 ∧ (f y, f x) ∉ q.2 := by
  refine ((D.piece q hq).region.mem_sides (D.simple_map hq)).1 ?_
  rw [sides_map]; exact List.mem_map.2 ⟨_, h, rfl⟩

/-- A triangle that has a dart in common with a polygon is a part of it. -/
lemma triangle_subset (D : Dissection G S f n E Q) {q : List ℕ × Set (ι × ι)} (hq : q ∈ Q) {a b c : ι} {T : Set (ι × ι)} (hT : G.SubTriangle S a b c T)
    (hne : (T ∩ q.2).Nonempty) : T ⊆ q.2 := by
  refine hT.region.subset_of_sides hT.simple (D.piece q hq).region (D.simple_map hq) (fun x y hxy h => ?_) hne
  rw [sides_map, List.mem_map] at hxy
  obtain ⟨⟨u, v⟩, huv, e⟩ := hxy
  simp only [Prod.map_apply, Prod.mk.injEq] at e
  have hlt := mem_of_mem_sides huv
  have hu := D.core u ((D.piece q hq).lt u hlt.1)
  have hv := D.core v ((D.piece q hq).lt v hlt.2)
  rw [e.1] at hu; rw [e.2] at hv
  exact ((hT.region.mem_sides hT.simple).1 (hT.side hu hv h.1)).2 h.2

/-- A named node with a face in a polygon is a corner. -/
lemma corner (D : Dissection G S f n E Q) {q : List ℕ × Set (ι × ι)} (hq : q ∈ Q) {a : ℕ} (ha : a < n) {y : ι} (h : (f a, y) ∈ q.2 ∨ (y, f a) ∈ q.2) :
    a ∈ q.1 := by
  have h1 := ((D.piece q hq).region.mem_or_inner h).resolve_right ((D.piece q hq).node a ha)
  obtain ⟨b, hb, e⟩ := List.mem_map.1 h1
  rw [← D.inj b ((D.piece q hq).lt b hb) a ha e]; exact hb

/-- **A new node** `w` as third node of the face on the side `a → b` of a polygon. -/
theorem insert {a b : ℕ} {l : List ℕ} (D : Dissection G S f n E ((a :: b :: l, R) :: Q)) {w : ι} {T : Set (ι × ι)} (hw : w ∈ G.coreNodes S)
    (hnew : ∀ i < n, f i ≠ w) (hT : G.SubTriangle S (f a) (f b) w T) :
    ∃ f' : ℕ → ι, (∀ i < n, f' i = f i) ∧ Dissection G S f' (n + 1) ((a, n) :: (b, n) :: E) (([a, b, n], T) :: (a :: n :: b :: l, R \ T) :: Q) := by
  have hR := D.piece _ List.mem_cons_self
  have hs := D.simple_map (q := (a :: b :: l, R)) List.mem_cons_self
  have han : a < n := hR.lt a (by simp)
  have hbn : b < n := hR.lt b (by simp)
  have hab := D.of_side (q := (a :: b :: l, R)) List.mem_cons_self (x := a) (y := b) List.mem_cons_self
  have hT1 := (hT.region.mem_sides hT.simple).1 (mem_sides_triangle.2 (Or.inl ⟨rfl, rfl⟩))
  have hT2 := (hT.region.mem_sides hT.simple).1 (mem_sides_triangle.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hT3 := (hT.region.mem_sides hT.simple).1 (mem_sides_triangle.2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hTR : T ⊆ R := D.triangle_subset (q := (a :: b :: l, R)) List.mem_cons_self hT ⟨_, hT1.1, hab.1⟩
  let f' : ℕ → ι := fun i => if i = n then w else f i
  have fn : f' n = w := by simp [f']
  have fo : ∀ i < n, f' i = f i := fun i hi => by simp [f', hi.ne]
  have h3 := D.three
  have fmap : ∀ P : List ℕ, (∀ a ∈ P, a < n) → P.map f' = P.map f := fun P hP => List.map_congr_left fun a ha => fo a (hP a ha)
  have hsub : E ⊆ (a, n) :: (b, n) :: E := fun e he => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
  -- a polygon keeps its properties, if the new faces are not in it
  have keep : ∀ (R' : Set (ι × ι)), Disjoint R' T → (∀ i < n, ¬ G.Inner R' (f i)) → (∀ e ∈ E, ¬ ((f e.1, f e.2) ∈ R' ∧ (f e.2, f e.1) ∈ R')) →
      (∀ i < n + 1, ¬ G.Inner R' (f' i)) ∧ ∀ e ∈ (a, n) :: (b, n) :: E, ¬ ((f' e.1, f' e.2) ∈ R' ∧ (f' e.2, f' e.1) ∈ R') := by
    intro R' hdis h1 h2
    refine ⟨fun i hi => ?_, fun e he => ?_⟩
    · by_cases hin : i = n
      · rw [hin, fn]; exact fun h => Set.disjoint_left.1 hdis (h _ (hT.region.faces.adj hT3.1)).1 hT3.1
      · rw [fo i (by omega)]; exact h1 i (by omega)
    · rcases List.mem_cons.1 he with rfl | he
      · simp only [fn, fo a han]; exact fun h => Set.disjoint_left.1 hdis h.2 hT3.1
      rcases List.mem_cons.1 he with rfl | he
      · simp only [fn, fo b hbn]; exact fun h => Set.disjoint_left.1 hdis h.1 hT2.1
      · rw [fo _ (D.edge_lt e he).1, fo _ (D.edge_lt e he).2]; exact h2 e he
  have hne : ∀ R' : Set (ι × ι), Disjoint R' T → R' ≠ S := fun R' h e => Set.disjoint_left.1 h (e ▸ hT.subset hT1.1) hT1.1
  have hcore : ∀ i < n + 1, f' i ∈ G.coreNodes S := by
    intro i hi
    by_cases hin : i = n
    · rw [hin, fn]; exact hw
    · rw [fo i (by omega)]; exact D.core i (by omega)
  have hadj : ∀ e ∈ (a, n) :: (b, n) :: E, G.Adj (f' e.1) (f' e.2) := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · simp only [fn, fo a han]; exact G.symm (hT.region.faces.adj hT3.1)
    rcases List.mem_cons.1 he with rfl | he
    · simp only [fn, fo b hbn]; exact hT.region.faces.adj hT2.1
    · rw [fo _ (D.edge_lt e he).1, fo _ (D.edge_lt e he).2]; exact D.edge_adj e he
  have hlt : ∀ e ∈ (a, n) :: (b, n) :: E, e.1 < n + 1 ∧ e.2 < n + 1 := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨by simp only; omega, by simp⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨by simp only; omega, by simp⟩
    · have := D.edge_lt e he; omega
  have hdisj := List.pairwise_cons.1 D.disj
  refine ⟨f', fo, ?_⟩
  refine
    { region := by rw [fo 0 (by omega), fo 1 (by omega), fo 2 (by omega)]; exact D.region
      simple := by rw [fo 0 (by omega), fo 1 (by omega), fo 2 (by omega)]; exact D.simple
      three := by omega
      inj := ?_
      core := hcore
      edge_lt := hlt
      edge_adj := hadj
      piece := ?_
      disj := ?_
      cover := ?_ }
  · intro i hi j hj e
    by_cases h1 : i = n <;> by_cases h2 : j = n
    · rw [h1, h2]
    · rw [h1, fn, fo j (by omega)] at e; exact absurd e.symm (hnew j (by omega))
    · rw [h2, fn, fo i (by omega)] at e; exact absurd e (hnew i (by omega))
    · rw [fo i (by omega), fo j (by omega)] at e; exact D.inj i (by omega) j (by omega) e
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · -- the new face
      refine
        { simple := simple_triangle.2 ⟨fun e => (simple_triangle.1 hT.simple).1 (by rw [e]), by omega, by omega⟩
          lt := by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> omega
          region := by simp only [List.map_cons, List.map_nil, fn, fo a han, fo b hbn]; exact hT.region
          subset := hT.subset
          ne := fun _ => hT.ne
          node := fun i hi => (hcore i hi).2 _ _ _ _ hT
          edge := fun e he h => ((hT.region.mem_sides hT.simple).1 (hT.side (hcore _ (hlt e he).1) (hcore _ (hlt e he).2) h.1)).2 h.2
          side := ?_ }
      intro x y hxy
      rcases mem_sides_triangle.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hR.side _ _ List.mem_cons_self).mono hsub
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
    rcases List.mem_cons.1 hq with rfl | hq
    · -- what remains of the polygon
      obtain ⟨k1, k2⟩ := keep (R \ T) Set.disjoint_sdiff_left (fun i hi h => hR.node i hi (h.mono Set.sdiff_subset))
        (fun e he h => hR.edge e he ⟨h.1.1, h.2.1⟩)
      have hnl : n ∉ a :: b :: l := fun h => lt_irrefl n (hR.lt n h)
      refine
        { simple := ⟨?_, by simp⟩
          lt := ?_
          region := ?_
          subset := Set.sdiff_subset.trans hR.subset
          ne := fun _ => hne _ Set.disjoint_sdiff_left
          node := k1
          edge := k2
          side := ?_ }
      · have := (List.perm_middle (a := n) (l₁ := [a]) (l₂ := b :: l)).nodup_iff
        exact this.2 (List.nodup_cons.2 ⟨hnl, hR.simple.nodup⟩)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := hR.lt x (List.mem_cons_of_mem _ hx); omega
      · have hl : ∀ a ∈ l, a < n := fun x hx => hR.lt x (by simp [hx])
        simp only [List.map_cons, fn, fo a han, fo b hbn, fmap l hl]
        refine ⟨hR.region.faces.diff hT.region.faces, fun x y => ?_⟩
        rw [jump_diff hTR, bd_insert, hT.region.jump, hR.region.jump]; rfl
      · intro x y hxy
        rcases List.mem_cons.1 (show (x, y) ∈ (a, n) :: (n, b) :: arcs (b :: (l ++ [a])) from hxy) with e | h
        · rw [Prod.mk.injEq] at e; rw [e.1, e.2]; exact Or.inl (by simp)
        rcases List.mem_cons.1 h with e | h
        · rw [Prod.mk.injEq] at e; rw [e.1, e.2]; exact Or.inr (Or.inl (by simp))
        · exact (hR.side x y (List.mem_cons_of_mem _ h)).mono hsub
    · -- the other polygons
      have h := D.piece q (List.mem_cons_of_mem _ hq)
      have hd := hdisj.1 q hq
      obtain ⟨k1, k2⟩ := keep q.2 ((hd.mono_left hTR).symm) h.node h.edge
      exact
        { simple := h.simple
          lt := fun x hx => by have := h.lt x hx; omega
          region := by rw [fmap q.1 h.lt]; exact h.region
          subset := h.subset
          ne := fun _ => hne _ (hd.mono_left hTR).symm
          node := k1
          edge := k2
          side := fun x y hxy => (h.side x y hxy).mono hsub }
  · refine List.pairwise_cons.2 ⟨fun q hq => ?_, List.pairwise_cons.2 ⟨fun q hq => (hdisj.1 q hq).mono_left Set.sdiff_subset, hdisj.2⟩⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Set.disjoint_sdiff_right
    · exact (hdisj.1 q hq).mono_left hTR
  · intro d hd
    obtain ⟨q, hq, h⟩ := D.cover d hd
    rcases List.mem_cons.1 hq with rfl | hq
    · by_cases hdT : d ∈ T
      · exact ⟨_, List.mem_cons_self, hdT⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h, hdT⟩
    · exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq), h⟩

/-- **A chord** between two corners `x`, `y` of a polygon. -/
theorem chord {x y : ℕ} {l₁ l₂ : List ℕ} (D : Dissection G S f n E ((x :: l₁ ++ y :: l₂, R) :: Q)) (h1 : l₁ ≠ []) (h2 : l₂ ≠ [])
    (hxy : (f x, f y) ∈ R) (hyx : (f y, f x) ∈ R) {e : ℕ × ℕ} (he : e = (x, y) ∨ e = (y, x)) :
    ∃ L, Dissection G S f n (e :: E) ((y :: x :: l₁, L) :: (x :: y :: l₂, R \ L) :: Q) := by
  have hR := D.piece _ List.mem_cons_self
  have hs := D.simple_map (q := (x :: l₁ ++ y :: l₂, R)) List.mem_cons_self
  have hmap : (x :: l₁ ++ y :: l₂).map f = f x :: l₁.map f ++ f y :: l₂.map f := by simp
  have hreg := hR.region
  rw [hmap] at hs hreg
  obtain ⟨L, hLR, hL, hL'⟩ := hreg.cut hs (by simpa using h1) hxy hyx
  have hdisj := List.pairwise_cons.1 D.disj
  have hxn : x < n := hR.lt x (by simp)
  have hyn : y < n := hR.lt y (by simp)
  have hsub : E ⊆ e :: E := fun e he => List.mem_cons_of_mem _ he
  have hjxy : Joined (e :: E) x y := by
    rcases he with rfl | rfl
    · exact Or.inl List.mem_cons_self
    · exact Or.inr (Or.inl List.mem_cons_self)
  -- polygons that do not have the new edge inside
  have keep : ∀ (R' : Set (ι × ι)), ¬ ((f x, f y) ∈ R' ∧ (f y, f x) ∈ R') → (∀ e ∈ E, ¬ ((f e.1, f e.2) ∈ R' ∧ (f e.2, f e.1) ∈ R')) →
      ∀ e' ∈ e :: E, ¬ ((f e'.1, f e'.2) ∈ R' ∧ (f e'.2, f e'.1) ∈ R') := by
    intro R' h1 h2 e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · rcases he with rfl | rfl
      · exact h1
      · exact fun h => h1 h.symm
    · exact h2 e' he'
  have s1 := hR.simple.left h1
  have s2 := hR.simple.right h2
  have hinj := D.injOn (q := (x :: l₁ ++ y :: l₂, R)) List.mem_cons_self
  have m1 : ∀ z ∈ y :: x :: l₁, z ∈ x :: l₁ ++ y :: l₂ := by intro z hz; simp at hz ⊢; tauto
  have m2 : ∀ z ∈ x :: y :: l₂, z ∈ x :: l₁ ++ y :: l₂ := by intro z hz; simp at hz ⊢; tauto
  have r1 : G.IsRegion ((y :: x :: l₁).map f) L := by simpa using hL
  have r2 : G.IsRegion ((x :: y :: l₂).map f) (R \ L) := by simpa using hL'
  have f1 := (r1.mem_sides (s1.map fun a ha b hb => hinj a (m1 a ha) b (m1 b hb))).1 (show (f y, f x) ∈ _ from List.mem_cons_self)
  have f2 := (r2.mem_sides (s2.map fun a ha b hb => hinj a (m2 a ha) b (m2 b hb))).1 (show (f x, f y) ∈ _ from List.mem_cons_self)
  refine ⟨L,
    { D with
      edge_lt := ?_
      edge_adj := ?_
      piece := ?_
      disj := ?_
      cover := ?_ }⟩
  · intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · rcases he with rfl | rfl
      exacts [⟨hxn, hyn⟩, ⟨hyn, hxn⟩]
    · exact D.edge_lt e' he'
  · intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · rcases he with rfl | rfl
      exacts [hR.region.faces.adj hxy, hR.region.faces.adj hyx]
    · exact D.edge_adj e' he'
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact
        { simple := s1
          lt := fun z hz => hR.lt z (m1 z hz)
          region := r1
          subset := hLR.trans hR.subset
          ne := fun h e => hR.ne h (Set.Subset.antisymm hR.subset (e ▸ hLR))
          node := fun i hi h => hR.node i hi (h.mono hLR)
          edge := keep L (fun h => f1.2 h.1) fun e he h => hR.edge e he ⟨hLR h.1, hLR h.2⟩
          side := fun s t hst => by
            rcases List.mem_cons.1 (show (s, t) ∈ (y, x) :: arcs (x :: l₁ ++ [y]) from hst) with e | h
            · rw [Prod.mk.injEq] at e; rw [e.1, e.2]; exact hjxy.symm
            · exact (hR.side s t (mem_sides_cut.2 (Or.inl h))).mono hsub }
    rcases List.mem_cons.1 hq with rfl | hq
    · exact
        { simple := s2
          lt := fun z hz => hR.lt z (m2 z hz)
          region := r2
          subset := Set.sdiff_subset.trans hR.subset
          ne := fun h e => hR.ne h (Set.Subset.antisymm hR.subset (e ▸ Set.sdiff_subset))
          node := fun i hi h => hR.node i hi (h.mono Set.sdiff_subset)
          edge := keep _ (fun h => f2.2 h.2) fun e he h => hR.edge e he ⟨h.1.1, h.2.1⟩
          side := fun s t hst => by
            rcases List.mem_cons.1 (show (s, t) ∈ (x, y) :: arcs (y :: l₂ ++ [x]) from hst) with e | h
            · rw [Prod.mk.injEq] at e; rw [e.1, e.2]; exact hjxy
            · exact (hR.side s t (mem_sides_cut.2 (Or.inr h))).mono hsub }
    · have h := D.piece q (List.mem_cons_of_mem _ hq)
      exact { h with
        edge := keep _ (fun h' => Set.disjoint_left.1 (hdisj.1 q hq) hxy h'.1) h.edge
        side := fun s t hst => (h.side s t hst).mono hsub }
  · refine List.pairwise_cons.2 ⟨fun q hq => ?_, List.pairwise_cons.2 ⟨fun q hq => (hdisj.1 q hq).mono_left Set.sdiff_subset, hdisj.2⟩⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Set.disjoint_sdiff_right
    · exact (hdisj.1 q hq).mono_left hLR
  · intro d hd
    obtain ⟨q, hq, h⟩ := D.cover d hd
    rcases List.mem_cons.1 hq with rfl | hq
    · by_cases hdT : d ∈ L
      · exact ⟨_, List.mem_cons_self, hdT⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h, hdT⟩
    · exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq), h⟩

/-- **Common neighbours.** Let `x → y` be a side of a polygon, with the face `y, x, v` on the other side. A common neighbour `u` of `x` and `y` is `v`, or the polygon is the
triangle `x, y, u`: in a core every triangle is a face. -/
theorem common_neighbour (D : Dissection G S f n E Q) {x y u v : ℕ} {l : List ℕ} (hq : (x :: y :: l, R) ∈ Q) {T : Set (ι × ι)}
    (hT : G.SubTriangle S (f y) (f x) (f v) T) (hv : v < n) (hxu : Joined E x u) (hyu : Joined E y u) : u = v ∨ l = [u] := by
  have hP := D.piece _ hq
  obtain ⟨hxn, hun, axu, -⟩ := D.joined hxu
  obtain ⟨hyn, -, ayu, iyu⟩ := D.joined hyu
  have hxy := D.of_side hq (x := x) (y := y) List.mem_cons_self
  have hTyx := (hT.region.mem_sides hT.simple).1 (mem_sides_triangle.2 (Or.inl ⟨rfl, rfl⟩))
  have axy := hP.region.faces.adj hxy.1
  have cx := D.core x hxn
  have cy := D.core y hyn
  have cu := D.core u hun
  have hS1 : (f x, f y) ∈ S := hP.subset hxy.1
  have hS2 : (f y, f x) ∈ S := hT.subset hTyx.1
  rcases triangle_region D.region D.simple rfl cx cy cu axy ayu (G.symm axu) with ⟨T', hsub, hT'⟩ | ⟨T', hsub, hT'⟩
  · -- the triangle is on the side of the polygon
    have hs : Simple [f x, f y, f u] := simple_triangle.2 ⟨G.ne axy, G.ne ayu, (G.ne axu).symm⟩
    have h1 := (hT'.mem_sides hs).1 (mem_sides_triangle.2 (Or.inl ⟨rfl, rfl⟩))
    have h2 := (hT'.mem_sides hs).1 (mem_sides_triangle.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h3 := (hT'.mem_sides hs).1 (mem_sides_triangle.2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have hT'' : G.SubTriangle S (f x) (f y) (f u) T' := ⟨hs, hT', hsub, fun e => h1.2 (e ▸ hS2)⟩
    have hTR := D.triangle_subset hq hT'' ⟨_, h1.1, hxy.1⟩
    have hu : u ∈ x :: y :: l := D.corner hq hun (Or.inr (hTR h2.1))
    have sidesP : ∀ {s t : ℕ}, s ∈ x :: y :: l → t ∈ x :: y :: l → Joined E s t → (f s, f t) ∈ R → (s, t) ∈ sides (x :: y :: l) := by
      intro s t hs ht hj h
      refine mem_sides_of_map (D.injOn hq) hs ht ((hP.region.mem_sides (D.simple_map hq)).2 ⟨h, fun h' => ?_⟩)
      exact (D.joined hj).2.2.2 _ hq ⟨h, h'⟩
    have s1 := sidesP (by simp) hu hyu (hTR h2.1)
    have s2 := sidesP hu (by simp) hxu.symm (hTR h3.1)
    have hux : u ≠ x := by rintro rfl; exact G.ne axu rfl
    have e1 := after_second hP.simple.nodup s1
    right
    cases l with
    | nil => simp at e1; exact absurd e1.symm hux
    | cons c l =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at e1
      subst e1
      rw [before_first (l₁ := [y]) hP.simple.nodup s2]
  · -- the triangle is on the other side
    left
    have hs : Simple [f y, f x, f u] := simple_triangle.2 ⟨(G.ne axy).symm, G.ne axu, (G.ne ayu).symm⟩
    have h1 := (hT'.mem_sides hs).1 (mem_sides_triangle.2 (Or.inl ⟨rfl, rfl⟩))
    have h2 := (hT'.mem_sides hs).1 (mem_sides_triangle.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hT'' : G.SubTriangle S (f y) (f x) (f u) T' := ⟨hs, hT', hsub, fun e => h1.2 (e ▸ hS1)⟩
    have hin : T' ⊆ T := by
      refine hT'.subset_of_sides hs hT.region hT.simple (fun s t hst h => ?_) ⟨_, h1.1, hTyx.1⟩
      have hc : ∀ s ∈ [f y, f x, f v], s ∈ G.coreNodes S := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        exacts [cy, cx, D.core v hv]
      have := mem_of_mem_sides hst
      exact ((hT'.mem_sides hs).1 (hT''.side (hc s this.1) (hc t this.2) h.1)).2 h.2
    have := hT.side cx cu (hin h2.1)
    have hne := G.ne axy
    refine D.inj u hun v hv ?_
    rcases mem_sides_triangle.1 this with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact absurd e hne
    · exact e
    · exact absurd e (G.ne ayu).symm

end Dissection

end Cores

end Malfatti
