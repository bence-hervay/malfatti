import Modules.Cores.Search

/-!
# The list of cores is complete

`complete_leaves : Complete leaves`. Take a smallest region `S` that is not stacked, among those inside of the given one. All smaller triangles in `S` are stacked. The core nodes of `S` are the nodes that are not
strictly inside of a smaller triangle, and the search of `Enumerate` finds how they cut `S` into triangles (`Valid.exists_leaf`). If the outer nodes are given in the other
orientation, the same is done for the mirror image.

There are at least three core nodes inside, because the search finds no core with two, and the core with one makes `S` stacked.
-/

namespace Malfatti

namespace Cores

open Surface Enumerate

variable {ι : Type*} [Fintype ι] {G : Surface ι} {S : Set (ι × ι)}

/-! ### Regions in the two forms -/

namespace Surface

/-- A region in the sense of `Region`, as a set of darts. -/
def toSet (G : Surface ι) (S : ι → ι → Prop) : Set (ι × ι) := {d | G.Adj d.1 d.2 ∧ S d.1 d.2}

lemma Region.isRegion {u v w : ι} {S : ι → ι → Prop} (h : G.Region u v w S) : Simple [u, v, w] ∧ G.IsRegion [u, v, w] (G.toSet S) := by
  have hs : Simple [u, v, w] := simple_triangle.2 ⟨G.ne h.uv, G.ne h.vw, G.ne h.wu⟩
  refine ⟨hs, IsRegion.of_sides ⟨fun h => h.1, fun hd => ⟨G.adj_third hd.1, (h.faceSet hd.1).1 hd.2⟩⟩ hs fun x y => ?_⟩
  rw [mem_sides_triangle]
  constructor
  · intro hxy
    have ha : G.Adj x y := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h.uv, h.vw, h.wu]
    have := (h.bounds ha).2 hxy
    exact ⟨⟨ha, this.1⟩, fun h' => this.2 h'.2⟩
  · exact fun hxy => (h.bounds hxy.1.1).1 ⟨hxy.1.2, fun h' => hxy.2 ⟨G.symm hxy.1.1, h'⟩⟩

lemma IsRegion.toRegion {u v w : ι} (h : G.IsRegion [u, v, w] S) (hs : Simple [u, v, w]) : G.Region u v w fun x y => (x, y) ∈ S where
  uv := h.faces.adj ((h.mem_sides hs).1 (mem_sides_triangle.2 (Or.inl ⟨rfl, rfl⟩))).1
  vw := h.faces.adj ((h.mem_sides hs).1 (mem_sides_triangle.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))).1
  wu := h.faces.adj ((h.mem_sides hs).1 (mem_sides_triangle.2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))).1
  faceSet ha := (h.faces.next_iff ha).symm
  bounds _ := by rw [← h.mem_sides hs, mem_sides_triangle]

lemma within_iff {u v w : ι} {S : ι → ι → Prop} (h : G.IsRegion [u, v, w] (G.toSet S)) (hs : Simple [u, v, w]) {z : ι} :
    G.Within u v w S z ↔ G.Inner (G.toSet S) z := by
  constructor
  · rintro ⟨h1, h2, h3, y, hy, hS⟩
    exact h.inner (by simp [h1, h2, h3]) (Or.inl ⟨hy, hS⟩)
  · intro hz
    have hn : z ∉ [u, v, w] := fun h' => h.not_inner hs h' hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨y, hy⟩ := G.exists_adj z
    exact ⟨hn.1, hn.2.1, hn.2.2, y, hy, (hz y hy).1.2⟩

lemma toSet_mem (hS : G.IsFaces S) : G.toSet (fun x y => (x, y) ∈ S) = S := Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hS.adj h, h⟩⟩

/-! ### Stacked nodes do not depend on the order of the corners -/

lemma Stacked.rotate {u v w : ι} {J : Set ι} (h : G.Stacked u v w J) : G.Stacked v w u J := by
  cases h with
  | empty => exact Stacked.empty _ _ _
  | @insert _ _ _ d A B C hu hv hw dA dB dC hAB hBC hAC cA cB cC sA sB sC =>
    have e : Insert.insert d (A ∪ B ∪ C) = Insert.insert d (B ∪ C ∪ A) := by rw [Set.union_assoc, Set.union_comm]
    rw [e]
    exact Stacked.insert hv hw hu dB dC dA hBC hAC.symm hAB.symm cB cC cA sB sC sA

lemma Stacked.swap {G' : Surface ι} (hG : G.Adj = G'.Adj) {u v w : ι} {J : Set ι} (h : G.Stacked u v w J) : G'.Stacked v u w J := by
  induction h with
  | empty => exact Stacked.empty _ _ _
  | @insert u v w d A B C hu hv hw dA dB dC hAB hBC hAC cA cB cC _ _ _ iA iB iC =>
    have e : Insert.insert d (A ∪ B ∪ C) = Insert.insert d (A ∪ C ∪ B) := by rw [Set.union_assoc, Set.union_comm B C, ← Set.union_assoc]
    rw [e]
    rw [hG] at hu hv hw cA cB cC
    exact Stacked.insert hv hu hw dA dC dB hAC hBC.symm hAB (fun z hz y hy => by have := cA z hz y hy; tauto) (fun z hz y hy => by have := cC z hz y hy; tauto)
      (fun z hz y hy => by have := cB z hz y hy; tauto) iA iC iB

/-! ### The mirror image -/

/-- The same faces, seen from the other side. -/
def flip (S : Set (ι × ι)) : Set (ι × ι) := {d | (d.2, d.1) ∈ S}

omit [Fintype ι] in
@[simp] lemma mem_flip {x y : ι} : (x, y) ∈ flip S ↔ (y, x) ∈ S := Iff.rfl

omit [Fintype ι] in
lemma flip_flip : flip (flip S) = S := rfl

lemma IsRegion.mirror {a b c : ι} (h : G.IsRegion [a, b, c] S) : G.mirror.IsRegion [b, a, c] (flip S) := by
  refine ⟨⟨fun hd => G.symm (h.faces.adj hd), fun hd => h.faces.prev hd⟩, fun x y => ?_⟩
  have : Surface.jump (flip S) x y = Surface.jump S y x := rfl
  rw [this, h.jump, bd_swap, bd_triangle, bd_triangle, arc_rev a b, arc_rev c a, arc_rev b c]; ring

omit [Fintype ι] in
lemma simple_swap {a b c : ι} (h : Simple [a, b, c]) : Simple [b, a, c] := by
  have := simple_triangle.1 h; exact simple_triangle.2 ⟨this.1.symm, this.2.2.symm, this.2.1.symm⟩

lemma SubTriangle.mirror {a b c : ι} {R : Set (ι × ι)} (h : G.SubTriangle S a b c R) : G.mirror.SubTriangle (flip S) b a c (flip R) :=
  ⟨simple_swap h.simple, h.region.mirror, fun _ hd => h.subset hd, fun e => h.ne (by rw [← flip_flip (S := R), e, flip_flip])⟩

lemma inner_flip {z : ι} : G.mirror.Inner (flip S) z ↔ G.Inner S z := forall₂_congr fun _ _ => and_comm

lemma coreNodes_mirror (hS : G.IsFaces S) : G.mirror.coreNodes (flip S) = G.coreNodes S := by
  ext z
  constructor
  · rintro ⟨⟨y, hy⟩, h⟩
    exact ⟨⟨_, hS.next hy⟩, fun a b c R hR hi => h b a c (flip R) hR.mirror (inner_flip.2 hi)⟩
  · rintro ⟨⟨y, hy⟩, h⟩
    exact ⟨⟨_, hS.prev hy⟩, fun a b c R hR hi => h b a c (flip R) (SubTriangle.mirror (G := G.mirror) hR) ((inner_flip (G := G.mirror)).2 hi)⟩

end Surface

/-! ### The start of the search -/

/-- Every face of a region that is not stacked lies in a smaller triangle. -/
lemma exists_subTriangle {a b c : ι} (hS : G.IsRegion [a, b, c] S) (hns : ¬ G.Stacked a b c {z | G.Inner S z}) :
    ∀ d ∈ S, ∃ x y z R, G.SubTriangle S x y z R ∧ d ∈ R := by
  rintro ⟨u, v⟩ hd
  obtain ⟨hs, hF⟩ := exists_face (hS.faces.adj hd)
  refine ⟨_, _, _, _, ⟨hs, hF, ?_, fun e => hns ?_⟩, Or.inl rfl⟩
  · rintro ⟨x, y⟩ hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hd, hS.faces.next hd, hS.faces.prev hd]
  · have : {z | G.Inner S z} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
      rw [Set.mem_ofPred_eq, ← e] at hz
      obtain ⟨y, hy⟩ := G.exists_adj z
      refine hF.not_inner hs ?_ hz
      have := (hz y hy).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    rw [this]; exact Stacked.empty _ _ _

lemma Mask.congr {W A : ℕ} {E E' : List (ℕ × ℕ)} (h : Mask W E A) (hE : ∀ x y, Joined E x y ↔ Joined E' x y) : Mask W E' A :=
  fun x hx y hy => (h x hx y hy).trans (hE x y)

lemma mask_start {k : ℕ} (hk : 1 ≤ k) : Mask (k + 3) (start k).edges (start k).adj := by
  have h0 : Mask (k + 3) [] ((pair (k + 3) 0 1 ||| pair (k + 3) 1 2) ||| pair (k + 3) 2 0) := by
    intro x hx y hy
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, testBit_pair (by omega) (by omega) hy, testBit_pair (by omega) (by omega) hy,
      testBit_pair (by omega) (by omega) hy]
    simp only [Joined, List.not_mem_nil, false_or]
    omega
  refine ((h0.add (x := 0) (y := 3) (by omega) (by omega)).add (x := 1) (y := 3) (by omega) (by omega)).congr fun x y => ?_
  simp only [Joined, start, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- **The start**: the face on the first outer edge has a new node. -/
theorem exists_start {o : Fin 3 → ι} (hS : G.IsRegion [o 0, o 1, o 2] S) (hs : Simple [o 0, o 1, o 2]) (hface : ∀ d ∈ S, ∃ x y z R, G.SubTriangle S x y z R ∧ d ∈ R)
    {k : ℕ} (hk : (G.coreNodes S).ncard = k + 3) : 1 ≤ k ∧ ∃ f Q, (∀ i : Fin 3, f i = o i) ∧ Valid G S k (start k) f Q := by
  obtain ⟨n1, n2, n3⟩ := simple_triangle.1 hs
  let f : ℕ → ι := fun i => if i = 0 then o 0 else if i = 1 then o 1 else o 2
  have D : Dissection G S f 3 [] [([0, 1, 2], S)] := by
    refine
      { region := hS
        simple := hs
        three := le_rfl
        inj := ?_
        core := ?_
        edge_lt := by simp
        edge_adj := by simp
        piece := ?_
        disj := List.pairwise_singleton _ _
        cover := fun d hd => ⟨_, List.mem_cons_self, hd⟩ }
    · intro a ha b hb e
      interval_cases a <;> interval_cases b <;> simp [f, n1, n2, n3, n1.symm, n2.symm, n3.symm] at e ⊢
    · intro a ha
      exact corner_mem_coreNodes hS hs (Dissection.outer_mem (f := f) ha)
    · intro q hq
      obtain rfl := List.mem_singleton.1 hq
      exact
        { simple := ⟨by simp, by simp⟩
          lt := by intro a ha; simp at ha; omega
          region := hS
          subset := subset_rfl
          ne := fun h => absurd h (lt_irrefl 3)
          node := fun a ha => hS.not_inner hs (Dissection.outer_mem (f := f) ha)
          edge := by simp
          side := fun x y hxy => Or.inr (Or.inr (by have := mem_sides_triangle.1 hxy; omega)) }
  have h01 := (hS.mem_sides hs).1 (mem_sides_triangle.2 (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨w, hw, T, hT⟩ := exists_core_face (hS.ne_darts hs) hS.subset_darts (D.core 0 (by omega)) (D.core 1 (by omega)) (hface _ h01.1)
  have hTs := simple_triangle.1 hT.simple
  obtain ⟨f', hf', D'⟩ := D.insert hw (fun i hi e => by
    subst e
    interval_cases i
    · exact hTs.2.2 rfl
    · exact hTs.2.1 rfl
    · exact hT.ne (hT.region.unique hS hs)) hT
  have hk1 : 1 ≤ k := by have := D'.le_ncard; omega
  refine ⟨hk1, f', _, fun i => ?_, D', List.Perm.swap _ _ _, ?_, mask_start hk1⟩
  · rw [hf' i i.2]
    fin_cases i <;> rfl
  · intro P hP
    obtain rfl := List.mem_singleton.1 hP
    exact le_rfl

/-! ### The core -/

/-- The core of a region `S` that is not stacked, while all smaller triangles are, is in the list. -/
theorem exists_describes {o : Fin 3 → ι} (hS : G.IsRegion [o 0, o 1, o 2] S) (hs : Simple [o 0, o 1, o 2])
    (hst : ∀ a b c R, G.SubTriangle S a b c R → G.Stacked a b c {z | G.Inner R z}) (hns : ¬ G.Stacked (o 0) (o 1) (o 2) {z | G.Inner S z})
    {k : ℕ} (hk : (G.coreNodes S).ncard = k + 3) :
    1 ≤ k ∧ ∃ L ∈ leaves k, L.k = k ∧ ∃ f J, G.Describes o {z | G.Inner S z} L f J ∧ ∀ e ∈ L.edges, G.Adj (f e.1) (f e.2) := by
  have hface := exists_subTriangle hS hns
  obtain ⟨hk1, f₀, Q₀, hf₀, V⟩ := exists_start hS hs hface hk
  obtain ⟨L, hL, hLk, f, Q, hf, D, hp⟩ := V.exists_leaf hk hface le_rfl (m := 2 * k + 1) (by simp [load, start]; omega)
  have hfo : ∀ i : Fin 3, f i = o i := fun i => by rw [hf i (by have := i.2; simp only [start]; omega), hf₀]
  -- the faces of the leaf are the polygons of the dissection
  have hfaces : ∀ q ∈ Q, ∃ t ∈ L.faces, tri t = q.1 := fun q hq => List.mem_map.1 (hp.mem_iff.1 (List.mem_map.2 ⟨q, hq, rfl⟩))
  have hsub : ∀ {t : ℕ × ℕ × ℕ} {R : Set (ι × ι)}, (tri t, R) ∈ Q → G.SubTriangle S (f t.1) (f t.2.1) (f t.2.2) R := fun {t R} hq =>
    ⟨D.simple_map hq, (D.piece _ hq).region, (D.piece _ hq).subset, (D.piece _ hq).ne (by omega)⟩
  have hregion : ∀ t ∈ L.faces, ∃ R, (tri t, R) ∈ Q := by
    intro t ht
    obtain ⟨⟨P, R⟩, hq, e⟩ := List.mem_map.1 (hp.mem_iff.2 (List.mem_map.2 ⟨t, ht, rfl⟩))
    simp only at e
    exact ⟨R, e ▸ hq⟩
  let J : ℕ × ℕ × ℕ → Set ι := fun t => {z | ∃ R, (tri t, R) ∈ Q ∧ G.Inner R z}
  have hJ : ∀ {t : ℕ × ℕ × ℕ} {R : Set (ι × ι)}, (tri t, R) ∈ Q → J t = {z | G.Inner R z} := by
    intro t R hq
    ext z
    refine ⟨fun ⟨R', hq', hz⟩ => ?_, fun hz => ⟨R, hq, hz⟩⟩
    have := (hsub hq').region.unique (hsub hq).region (hsub hq).simple
    rw [Set.mem_ofPred_eq, ← this]; exact hz
  have hcorner : ∀ a < k + 3, 3 ≤ a → f a ∉ [f 0, f 1, f 2] := by
    intro a ha h3 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> have := D.inj _ ha _ (by omega) h <;> omega
  have hcore : ∀ a < k + 3, 3 ≤ a → G.Inner S (f a) := by
    intro a ha h3
    obtain ⟨y, hy⟩ := (D.core a ha).1
    exact (D.region.mem_or_inner (Or.inl hy)).resolve_left (hcorner a ha h3)
  have hlt : ∀ t ∈ L.faces, ∀ a ∈ tri t, a < k + 3 := fun t ht a ha => by
    obtain ⟨R, hq⟩ := hregion t ht; exact (D.piece _ hq).lt a ha
  have hdart : ∀ {a b : ℕ}, a < k + 3 → b < k + 3 → (f a, f b) ∈ S → Joined L.edges a b := by
    intro a b ha hb h
    obtain ⟨q, hq, hd⟩ := D.cover _ h
    obtain ⟨t, ht, e⟩ := hfaces q hq
    have hq' : (tri t, q.2) ∈ Q := e ▸ hq
    have h1 := (hsub hq').side (D.core a ha) (D.core b hb) hd
    exact (D.piece q hq).side a b (mem_sides_of_map (D.injOn hq) (D.corner hq ha (Or.inl hd)) (D.corner hq hb (Or.inr hd)) (by rw [← e]; exact h1))
  refine ⟨hk1, L, hL, hLk, f, J, ?_, D.edge_adj⟩
  subst hLk
  exact
    { outer := hfo
      inj := D.inj
      mem := fun a h3 ha => hcore a ha h3
      nodup := by
        refine List.Nodup.of_map tri (hp.nodup_iff.1 ?_)
        rw [List.Nodup, List.pairwise_map]
        refine D.disj.imp_of_mem fun {q q'} hq hq' hd e => ?_
        obtain ⟨d, hd'⟩ := (D.piece q hq).region.nonempty (D.simple_map hq)
        have := (D.piece q hq).region.unique (by rw [e]; exact (D.piece q' hq').region) (D.simple_map hq)
        exact Set.disjoint_left.1 hd hd' (this ▸ hd')
      face_lt := fun t ht => ⟨hlt t ht _ (by simp [tri]), hlt t ht _ (by simp [tri]), hlt t ht _ (by simp [tri])⟩
      edge_lt := D.edge_lt
      edge := by
        intro a ha b hb hab
        have key : Joined L.edges a b := by
          by_cases h1 : (f a, f b) ∈ S
          · exact hdart ha hb h1
          · by_cases h2 : (f b, f a) ∈ S
            · exact (hdart hb ha h2).symm
            · have : ∀ {a b : ℕ}, a < L.k + 3 → G.Adj (f a) (f b) → (f a, f b) ∉ S → a < 3 := by
                intro a b ha hab h
                by_contra h3
                exact h (hcore a ha (by omega) _ hab).1
              exact Or.inr (Or.inr ⟨this ha hab h1, this hb (G.symm hab) h2, fun e => G.ne hab (by rw [e])⟩)
        rcases key with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨h.1, h.2.1⟩)]
      sub := fun t ht z ⟨R, hq, hz⟩ => hz.mono (hsub hq).subset
      notMem := fun t ht a ha ⟨R, hq, hz⟩ => (D.core a ha).2 _ _ _ _ (hsub hq) hz
      disj := by
        intro t ht t' ht' hne
        refine Set.disjoint_left.2 fun z ⟨R, hq, hz⟩ ⟨R', hq', hz'⟩ => ?_
        obtain ⟨y, hy⟩ := G.exists_adj z
        have hsymm : Std.Symm fun q q' : List ℕ × Set (ι × ι) => Disjoint q.2 q'.2 := ⟨fun _ _ h => h.symm⟩
        have hne' : (tri t, R) ≠ (tri t', R') := fun e => hne (by
          have := (Prod.mk.inj e).1
          simp only [tri, List.cons.injEq, and_true] at this
          exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2))
        have := D.disj.forall hq hq' hne'
        exact Set.disjoint_left.1 this (hz y hy).1 (hz' y hy).1
      cover := by
        intro z hz
        obtain ⟨y, hy⟩ := G.exists_adj z
        obtain ⟨q, hq, hd⟩ := D.cover _ (hz y hy).1
        obtain ⟨t, ht, e⟩ := hfaces q hq
        rcases (D.piece q hq).region.mem_or_inner (Or.inl hd) with h | h
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
          have ha' := (D.piece q hq).lt a ha
          refine Or.inl ⟨a, ?_, ha', rfl⟩
          by_contra h3
          exact D.region.not_inner D.simple (Dissection.outer_mem (by omega)) hz
        · exact Or.inr ⟨t, ht, q.2, by rw [e]; exact hq, h⟩
      stacked := by
        intro t ht
        obtain ⟨R, hq⟩ := hregion t ht
        rw [hJ hq]; exact hst _ _ _ _ (hsub hq)
      closed := by
        intro t ht z ⟨R, hq, hz⟩ y hy
        rcases (hsub hq).region.mem_or_inner (Or.inl (hz y hy).2) with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact Or.inr h
        · exact Or.inl ⟨R, hq, h⟩ }

/-- A core has at least three inner nodes. -/
theorem three_le {o : Fin 3 → ι} (hS : G.IsRegion [o 0, o 1, o 2] S) (hs : Simple [o 0, o 1, o 2])
    (hst : ∀ a b c R, G.SubTriangle S a b c R → G.Stacked a b c {z | G.Inner R z}) (hns : ¬ G.Stacked (o 0) (o 1) (o 2) {z | G.Inner S z})
    {k : ℕ} (hk : (G.coreNodes S).ncard = k + 3) : 3 ≤ k := by
  obtain ⟨hk1, L, hL, -, f, J, h, hadj⟩ := exists_describes hS hs hst hns hk
  by_contra hk3
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · -- one node: it touches the three outer nodes, and the three parts are stacked
    have e : leaves 1 = [⟨1, [(2, 3), (0, 3), (1, 3)], [(2, 3, 1), (0, 3, 2), (0, 1, 3)]⟩] := rfl
    rw [e, List.mem_singleton] at hL
    subst hL
    have o0 : f 0 = o 0 := h.outer 0
    have o1 : f 1 = o 1 := h.outer 1
    have o2 : f 2 = o 2 := h.outer 2
    have tA : (0, 1, 3) ∈ [(2, 3, 1), (0, 3, 2), (0, 1, 3)] := by simp
    have tB : (2, 3, 1) ∈ [(2, 3, 1), (0, 3, 2), (0, 1, 3)] := by simp
    have tC : (0, 3, 2) ∈ [(2, 3, 1), (0, 3, 2), (0, 1, 3)] := by simp
    refine hns ?_
    have hI : {z | G.Inner S z} = insert (f 3) (J (0, 1, 3) ∪ J (2, 3, 1) ∪ J (0, 3, 2)) := by
      refine Set.Subset.antisymm (fun z hz => ?_) ?_
      · rcases h.cover z hz with ⟨a, h3, h4, rfl⟩ | ⟨t, ht, hzt⟩
        · obtain rfl : a = 3 := by simp only at h4; omega
          exact Or.inl rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          exacts [Or.inr (Or.inl (Or.inr hzt)), Or.inr (Or.inr hzt), Or.inr (Or.inl (Or.inl hzt))]
      · refine Set.insert_subset (h.mem 3 le_rfl (by simp)) (Set.union_subset (Set.union_subset (h.sub _ tA) (h.sub _ tB)) (h.sub _ tC))
    rw [hI, ← o0, ← o1, ← o2]
    refine Stacked.insert (G.symm (hadj (0, 3) (by simp))) (G.symm (hadj (1, 3) (by simp))) (G.symm (hadj (2, 3) (by simp))) (h.notMem _ tA 3 (by simp))
      (h.notMem _ tB 3 (by simp)) (h.notMem _ tC 3 (by simp)) (h.disj _ tA _ tB (by simp)) (h.disj _ tB _ tC (by simp)) (h.disj _ tA _ tC (by simp))
      (h.closed _ tA) (fun z hz y hy => ?_) (fun z hz y hy => ?_) (h.stacked _ tA) (h.stacked _ tB).rotate.rotate (h.stacked _ tC).rotate.rotate
    · have := h.closed _ tB z hz y hy
      simp only at this
      tauto
    · have := h.closed _ tC z hz y hy
      simp only at this
      tauto
  · have e : leaves 2 = [] := rfl
    rw [e] at hL
    exact absurd hL List.not_mem_nil

/-- The same for every order of the outer nodes. -/
theorem exists_describes_order {u v w : ι} (hS : G.IsRegion [u, v, w] S) (hs : Simple [u, v, w])
    (hst : ∀ a b c R, G.SubTriangle S a b c R → G.Stacked a b c {z | G.Inner R z}) (hns : ¬ G.Stacked u v w {z | G.Inner S z})
    {k : ℕ} (hk : (G.coreNodes S).ncard = k + 3) (o : Fin 3 → ι) (ho : Set.range o = {u, v, w}) :
    ∃ L ∈ leaves k, L.k = k ∧ ∃ f J, G.Describes o {z | G.Inner S z} L f J := by
  -- the statement for the given orientation, and for the other one
  have even : ∀ {u v w : ι}, G.IsRegion [u, v, w] S → Simple [u, v, w] → ¬ G.Stacked u v w {z | G.Inner S z} → o 0 = u → o 1 = v → o 2 = w →
      ∃ L ∈ leaves k, L.k = k ∧ ∃ f J, G.Describes o {z | G.Inner S z} L f J := by
    rintro _ _ _ hS hs hns rfl rfl rfl
    obtain ⟨-, L, hL, e, f, J, h, -⟩ := exists_describes hS hs hst hns hk
    exact ⟨L, hL, e, f, J, h⟩
  have odd : ∀ {u v w : ι}, G.IsRegion [u, v, w] S → Simple [u, v, w] → ¬ G.Stacked u v w {z | G.Inner S z} → o 0 = v → o 1 = u → o 2 = w →
      ∃ L ∈ leaves k, L.k = k ∧ ∃ f J, G.Describes o {z | G.Inner S z} L f J := by
    rintro _ _ _ hS hs hns rfl rfl rfl
    have hI : ∀ R : Set (ι × ι), {z | G.mirror.Inner (flip R) z} = {z | G.Inner R z} := fun R => Set.ext fun z => inner_flip
    obtain ⟨-, L, hL, e, f, J, h, -⟩ := exists_describes (G := G.mirror) (S := flip S) hS.mirror (simple_swap hs) (fun a b c R hR => by
        have h1 := hst b a c (flip R) (SubTriangle.mirror (G := G.mirror) hR)
        have h2 : {z | G.mirror.Inner R z} = {z | G.Inner (flip R) z} := hI (flip R)
        rw [h2]; exact Stacked.swap (G := G) (G' := G.mirror) rfl h1) (by rw [hI]; exact fun h => hns (Stacked.swap (G := G.mirror) (G' := G) rfl h)) (by rw [coreNodes_mirror hS.faces]; exact hk)
    rw [hI] at h
    exact ⟨L, hL, e, f, J, { h with
      edge := h.edge
      stacked := fun t ht => (Stacked.swap (G := G.mirror) (G' := G) rfl (h.stacked t ht)).swap (G := G) (G' := G) rfl
      closed := h.closed }⟩
  have hs' := simple_triangle.1 hs
  have hr : ∀ i, o i = u ∨ o i = v ∨ o i = w := fun i => by have : o i ∈ Set.range o := ⟨i, rfl⟩; rw [ho] at this; simpa using this
  have hr' : ∀ x, x = u ∨ x = v ∨ x = w → x = o 0 ∨ x = o 1 ∨ x = o 2 := fun x hx => by
    have : x ∈ Set.range o := by rw [ho]; simpa using hx
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  have hu := hr' u (Or.inl rfl)
  have hv := hr' v (Or.inr (Or.inl rfl))
  have hw := hr' w (Or.inr (Or.inr rfl))
  have hns₁ : ¬ G.Stacked v w u {z | G.Inner S z} := fun h => hns h.rotate.rotate
  have hns₂ : ¬ G.Stacked w u v {z | G.Inner S z} := fun h => hns h.rotate
  rcases hr 0 with h0 | h0 | h0 <;> rcases hr 1 with h1 | h1 | h1 <;> rcases hr 2 with h2 | h2 | h2
  all_goals first
    | exact even hS hs hns h0 h1 h2
    | exact even hS.rotate hs.rotate hns₁ h0 h1 h2
    | exact even hS.rotate.rotate hs.rotate.rotate hns₂ h0 h1 h2
    | exact odd hS hs hns h0 h1 h2
    | exact odd hS.rotate hs.rotate hns₁ h0 h1 h2
    | exact odd hS.rotate.rotate hs.rotate.rotate hns₂ h0 h1 h2
    | (exfalso; rw [h0, h1, h2] at hu hv hw; have a1 := hs'.1; have a2 := hs'.2.1; have a3 := hs'.2.2; have b1 := a1.symm; have b2 := a2.symm
       have b3 := a3.symm; tauto)

/-- **Every core is in the list.** -/
theorem complete_leaves : Complete leaves := by
  intro n G a b c S₀ hS₀ hns₀
  obtain ⟨hs₀, hR₀⟩ := hS₀.isRegion
  have hW : ∀ {u v w : Fin 3 ⊕ Fin n} {S : Set ((Fin 3 ⊕ Fin n) × (Fin 3 ⊕ Fin n))}, G.IsRegion [u, v, w] S → Simple [u, v, w] →
      {z | G.Within u v w (fun x y => (x, y) ∈ S) z} = {z | G.Inner S z} := by
    intro u v w S hS hs
    have e := toSet_mem hS.faces
    ext z
    rw [Set.mem_ofPred_eq, within_iff (by rw [e]; exact hS) hs, e]; rfl
  have hW₀ : {z | G.Within a b c S₀ z} = {z | G.Inner (G.toSet S₀) z} := Set.ext fun z => within_iff hR₀ hs₀
  rw [hW₀] at hns₀
  -- a smallest region that is not stacked
  obtain ⟨S, hS⟩ := (Set.toFinite {S | S ⊆ G.toSet S₀ ∧ ∃ u v w, Simple [u, v, w] ∧ G.IsRegion [u, v, w] S ∧ ¬ G.Stacked u v w {z | G.Inner S z}}).exists_minimal
    ⟨_, subset_rfl, a, b, c, hs₀, hR₀, hns₀⟩
  obtain ⟨⟨hsub, u, v, w, hs, hR, hns⟩, hmin⟩ := hS
  have hst : ∀ x y z R, G.SubTriangle S x y z R → G.Stacked x y z {t | G.Inner R t} := by
    intro x y z R hT
    by_contra h
    exact hT.ne (Set.Subset.antisymm hT.subset (hmin ⟨hT.subset.trans hsub, x, y, z, hT.simple, hT.region, h⟩ hT.subset))
  let o : Fin 3 → Fin 3 ⊕ Fin n := ![u, v, w]
  have h3 : ({u, v, w} : Set (Fin 3 ⊕ Fin n)).ncard = 3 := by
    have := simple_triangle.1 hs
    rw [Set.ncard_eq_three]; exact ⟨u, v, w, this.1, this.2.2.symm, this.2.1, rfl⟩
  have hcard : 3 ≤ (G.coreNodes S).ncard := by
    refine h3.symm.le.trans ?_
    refine Set.ncard_le_ncard (fun z hz => corner_mem_coreNodes hR hs ?_) (Set.toFinite _)
    simpa using hz
  obtain ⟨k, hk⟩ : ∃ k, (G.coreNodes S).ncard = k + 3 := ⟨_, (Nat.sub_add_cancel hcard).symm⟩
  refine ⟨u, v, w, fun x y => (x, y) ∈ S, hR.toRegion hs, fun x y _ h => (hsub h).2, k, three_le (o := o) hR hs hst hns hk, ?_, fun o' ho' => ?_⟩
  · -- the core nodes are the corners and nodes inside
    rw [hW hR hs]
    have h1 : G.coreNodes S ⊆ {z | G.Inner S z} ∪ {u, v, w} := by
      intro z hz
      obtain ⟨y, hy⟩ := hz.1
      rcases hR.mem_or_inner (Or.inl hy) with h | h
      · exact Or.inr (by simpa using h)
      · exact Or.inl h
    have h2 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    omega
  · rw [hW hR hs]
    exact exists_describes_order hR hs hst hns hk o' ho'

end Cores

end Malfatti
