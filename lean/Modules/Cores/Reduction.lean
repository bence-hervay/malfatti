import Modules.Cores.Corner
import Modules.General.Reduction

/-!
# If all cores lose, optimal packings lie in the gasket

`optimalInGasket_of_loses`: let `leaves k` contain all cores with `k` discs (`Complete`), and let all of them lose in the whole triangle, in corner regions and in gaps
(`LosesT`, `LosesC`, `LosesG`). Then the discs of every optimal packing of at most `n` discs are discs of the gasket.

Proof. The contacts of an optimal packing form a surface (`ContactSurface`). If it is stacked, all discs are gasket discs. Otherwise there is a region that is a core with stacked discs
in its faces. The nodes within the region are the discs on the inner side of its circle (`ContactSurface.within_iff`), so other discs in the region overlap nothing outside of it. A similarity moves
the region to its normal form, and there the core loses, which contradicts `Packing.Optimal.not_losesIn`.
-/

namespace Malfatti

open Triangle LVec Variational Packing

namespace Cores

variable {T : Triangle} {m : ℕ} {P : Packing T m}

/-- The discs `D` are not in `I`, so `I` has at most `m - |D|` elements. -/
lemma ncard_add_le {I : Set (Node m)} (hI : ∀ s, .inl s ∉ I) (D : Finset (Fin m)) (hD : ∀ i ∈ D, .inr i ∉ I) : I.ncard + D.card ≤ m := by
  classical
  have h : I ⊆ Sum.inr '' (↑(Finset.univ \ D) : Set (Fin m)) := by
    rintro (s | i) hz
    · exact absurd hz (hI s)
    · exact ⟨i, by simpa using fun h => hD i h hz, rfl⟩
  have h1 := Set.ncard_le_ncard h
  rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ,
    Fintype.card_fin] at h1
  have h2 := Finset.card_le_univ D
  rw [Fintype.card_fin] at h2
  omega

/-- The faces without the outer one are the region between the three sides. -/
lemma ContactSurface.whole_region (C : ContactSurface P) : C.Region (.inl 0) (.inl 1) (.inl 2) fun u v => ¬ IsOuter u v where
  uv := C.adj_iff.2 (show (0 : Fin 3) ≠ 1 by decide)
  vw := C.adj_iff.2 (show (1 : Fin 3) ≠ 2 by decide)
  wu := C.adj_iff.2 (show (2 : Fin 3) ≠ 0 by decide)
  faceSet := by
    have key : ∀ {u v}, IsOuter u v → IsOuter v (C.third u v) := by
      rintro _ _ ⟨s, rfl, rfl⟩
      rw [C.third_outer]
      exact ⟨s + 2, by rw [fin3_add_two_add_one], rfl⟩
    intro u v h
    refine not_congr ⟨key, fun ho => ?_⟩
    have h1 := key (key ho)
    have e := C.third_third (C.adj_third h)
    rw [C.third_third h] at h1 e
    rwa [e] at h1
  bounds := by
    intro a b _
    have dec : ∀ x y : Fin 3, ((¬ ∃ s, x = s + 1 ∧ y = s) ∧ ∃ s, y = s + 1 ∧ x = s) ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := by decide
    rcases a with x | i <;> rcases b with y | j
    · simpa [IsOuter] using dec x y
    all_goals simp [IsOuter]

section Regions

variable (hP : P.Optimal) (hr : ∀ i, 0 < (P.disc i).r) (C : ContactSurface P) {leaves : ℕ → List Leaf} {n k : ℕ} {I : Set (Node m)}

/-- For every order of the outer nodes, the region is one of the computed cores. -/
def IsCore (C : ContactSurface P) (leaves : ℕ → List Leaf) (k : ℕ) (I : Set (Node m)) (u v w : Node m) : Prop :=
  ∀ o : Fin 3 → Node m, Set.range o = {u, v, w} → ∃ L ∈ leaves k, L.k = k ∧ ∃ f J, C.Describes o I L f J

variable {u v w : Node m}

lemma IsCore.cyc (h : IsCore C leaves k I u v w) : IsCore C leaves k I v w u := fun o ho => h o (by
  rw [ho]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

include hr in
/-- Contacts of the discs within a region stay in the region or go to the outer nodes. -/
lemma region_closed (t : Triple P u v w) (hp : Pos P u v w) (hI : ∀ z, z ∈ I ↔ Inner P u v w z) {o : Fin 3 → Node m} (ho : Set.range o = {u, v, w}) :
    ∀ z ∈ I, ∀ y, C.Adj z y → y ∈ I ∨ ∃ i, y = o i := by
  intro z hz y hy
  by_cases h : y ∈ ({u, v, w} : Set (Node m))
  · rw [← ho] at h
    obtain ⟨i, hi⟩ := h
    exact Or.inr ⟨i, hi.symm⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact Or.inl ((hI y).2 (t.inner_of_adj hr hp (C.adj_iff.1 hy) h.1 h.2.1 h.2.2 ((hI z).1 hz)))

include hP hr in
/-- **There is no core in a gap.** -/
lemma no_core_gap (hG : ∀ k N, 3 ≤ k → k ≤ N → N + 2 ≤ n → ∀ L ∈ leaves k, ∀ x s, GapShape x s → LosesG x s L N) (hm : m ≤ n) (hk : 3 ≤ k) (hkN : k ≤ I.ncard)
    (hc : IsCore C leaves k I u v w) (t : Triple P u v w) (hp : Pos P u v w) (hI : ∀ z, z ∈ I ↔ Inner P u v w z) {i j : Fin m} (hv : v = .inr i)
    (hw : w = .inr j) : False := by
  obtain ⟨x, κ, s, c, φ, hx, hshape, hsim, hφ, hpl⟩ := gap_region hr t hp (Or.inr ⟨i, hv⟩) (Or.inl ⟨i, hv⟩) (Or.inl ⟨j, hw⟩) hI
  have hside : ∀ s, .inl s ∉ I := fun s hs => t.side_not_inner hr hp s ((hI _).1 hs)
  have hN : I.ncard + 2 ≤ m := by
    have hij : i ≠ j := fun e => t.vw.ne (by rw [hv, hw, e])
    rw [← Finset.card_pair hij]
    refine ncard_add_le hside _ fun a ha hin => ?_
    obtain ⟨-, h2, h3⟩ := Triple.inner_ne ((hI _).1 hin)
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact h2 hv.symm
    · rw [Finset.mem_singleton.1 ha] at h3; exact h3 hw.symm
  obtain ⟨L, hL, -, f, J, hD⟩ := hc x hx
  have hl := (hG k I.ncard hk hkN (by omega) L hL κ s hshape).map hsim
  simp only [hφ] at hl
  refine hP.not_losesIn hr C.adj_iff hD hside (region_closed hr C t hp hI hx) hl ?_
  rintro g ⟨g₀, ⟨l, hnod, rfl⟩, rfl⟩
  exact hpl l hnod

include hP hr in
/-- **There is no core in a corner region.** -/
lemma no_core_corner (hC : ∀ k N, 3 ≤ k → k ≤ N → N + 1 ≤ n → ∀ L ∈ leaves k, ∀ T : Triangle, LosesC T L N) (hm : m ≤ n) (hk : 3 ≤ k) (hkN : k ≤ I.ncard)
    {a b : Fin 3} {j : Fin m} (hc : IsCore C leaves k I (.inl a) (.inl b) (.inr j)) (t : Triple P (.inl a) (.inl b) (.inr j))
    (hp : Pos P (.inl a) (.inl b) (.inr j)) (hI : ∀ z, z ∈ I ↔ Inner P (.inl a) (.inl b) (.inr j) z) : False := by
  obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin 3, a = i + 1 ∧ b = i + 2 := by
    rcases fin3_ne_cases t.uv with rfl | rfl
    · exact ⟨a + 2, by rw [fin3_add_two_add_one], by rw [fin3_add_two_add_two]⟩
    · exact absurd hp (not_pos_outer hr b _)
  obtain ⟨c, φ, hsim, hφ, hpl⟩ := corner_region hr t hp hI (Equiv.addRight i) (by simp)
  have hside : ∀ s, .inl s ∉ I := fun s hs => t.side_not_inner hr hp s ((hI _).1 hs)
  have hN : I.ncard + 1 ≤ m := by
    rw [← Finset.card_singleton j]
    refine ncard_add_le hside _ fun a ha hin => ?_
    obtain ⟨-, -, h3⟩ := Triple.inner_ne ((hI _).1 hin)
    rw [Finset.mem_singleton.1 ha] at h3; exact h3 rfl
  have hx : Set.range ![(.inr j : Node m), .inl (i + 1), .inl (i + 2)] = {.inl (i + 1), .inl (i + 2), .inr j} := by
    ext z
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  obtain ⟨L, hL, -, f, J, hD⟩ := hc _ hx
  have hl := (hC k I.ncard hk hkN (by omega) L hL (T.perm (Equiv.addRight i))).map hsim
  simp only [hφ] at hl
  refine hP.not_losesIn hr C.adj_iff hD hside (region_closed hr C t hp hI hx) hl ?_
  rintro g ⟨g₀, ⟨l, hnod, hla, rfl⟩, rfl⟩
  exact hpl l hnod hla

include hP hr in
/-- **There is no core between the three sides.** -/
lemma no_core_whole (hT : ∀ k N, 3 ≤ k → k ≤ N → N ≤ n → ∀ L ∈ leaves k, ∀ T : Triangle, T.t 0 ≤ T.t 2 → T.t 2 ≤ T.t 1 → LosesT T L N) (hm : m ≤ n)
    (hk : 3 ≤ k) (hkN : k ≤ I.ncard) (hc : ∀ o : Fin 3 → Node m, Set.range o = Set.range Sum.inl → ∃ L ∈ leaves k, L.k = k ∧ ∃ f J, C.Describes o I L f J)
    (hside : ∀ s, .inl s ∉ I) (hdisc : ∀ i, .inr i ∈ I) : False := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_sorted T
  obtain ⟨φ, hsim, hφ⟩ := perm_sim T σ
  have hN : I.ncard ≤ m := by simpa using ncard_add_le hside ∅ (by simp)
  obtain ⟨L, hL, -, f, J, hD⟩ := hc (fun s => .inl (σ s)) (σ.surjective.range_comp Sum.inl)
  have hl := (hT k I.ncard hk hkN (by omega) L hL (T.perm σ) h1 h2).map hsim
  simp only [hφ] at hl
  refine hP.not_losesIn hr C.adj_iff hD hside (fun z _ y _ => ?_) hl ?_
  · rcases y with s | i
    · exact Or.inr ⟨σ.symm s, by simp⟩
    · exact Or.inl (hdisc i)
  · rintro g ⟨g₀, ⟨l, hnod, rfl⟩, rfl⟩
    exact whole_placed P σ hdisc hnod

end Regions

/-- **If all cores lose, the discs of optimal packings are discs of the gasket.** -/
theorem optimalInGasket_of_loses {n : ℕ} {leaves : ℕ → List Leaf} (hl : Complete leaves)
    (hT : ∀ k N, 3 ≤ k → k ≤ N → N ≤ n → ∀ L ∈ leaves k, ∀ T : Triangle, T.t 0 ≤ T.t 2 → T.t 2 ≤ T.t 1 → LosesT T L N)
    (hC : ∀ k N, 3 ≤ k → k ≤ N → N + 1 ≤ n → ∀ L ∈ leaves k, ∀ T : Triangle, LosesC T L N)
    (hG : ∀ k N, 3 ≤ k → k ≤ N → N + 2 ≤ n → ∀ L ∈ leaves k, ∀ x s, GapShape x s → LosesG x s L N) :
    ∀ m ≤ n, OptimalInGasket m := by
  intro m hm T P hP hr i₀
  obtain ⟨C⟩ := hP.exists_contactSurface hr i₀
  by_cases hst : C.Stacked (.inl 0) (.inl 1) (.inl 2) {z | C.Within (.inl 0) (.inl 1) (.inl 2) (fun u v => ¬ IsOuter u v) z}
  · -- all discs are stacked
    have hs : ∀ s : Fin 3, (.inl s : Node m) ∉ {z | C.Within (.inl 0) (.inl 1) (.inl 2) (fun u v => ¬ IsOuter u v) z} := by
      rintro s ⟨h0, h1, h2, -⟩
      fin_cases s
      · exact h0 rfl
      · exact h1 rfl
      · exact h2 rfl
    refine stacked_mem_gasket C.adj_iff.1 hr hst none .outer (hs 0) (hs 1) (hs 2) hs (by simp) i₀ ?_
    obtain ⟨y, hy⟩ := C.exists_adj (.inr i₀)
    exact ⟨by simp, by simp, by simp, y, hy, fun ⟨s, h, _⟩ => by simp at h⟩
  exfalso
  obtain ⟨u, v, w, S, hS, hsub, k, hk, hkN, hcore⟩ := hl m C.toSurface _ _ _ _ C.whole_region hst
  have hO : ∀ {a b}, IsOuter a b → ¬ S a b := fun {a b} ho hab => by
    have hadj : C.Adj a b := by
      obtain ⟨s, rfl, rfl⟩ := ho
      exact C.adj_iff.2 ((show ∀ s : Fin 3, s + 1 ≠ s by decide) s)
    exact hsub a b hadj hab ho
  by_cases hd : (∃ i, u = .inr i) ∨ (∃ i, v = .inr i) ∨ ∃ i, w = .inr i
  · obtain ⟨hp, hI⟩ := C.within_iff hr hS hO hd
    have t : Triple P u v w := ⟨C.adj_iff.1 hS.uv, C.adj_iff.1 hS.vw, C.adj_iff.1 hS.wu, hd⟩
    -- all that is needed does not depend on the first node
    have key : ∀ {u v w : Node m} {I : Set (Node m)}, k ≤ I.ncard → IsCore C leaves k I u v w → Triple P u v w → Pos P u v w →
        (∀ z, z ∈ I ↔ Inner P u v w z) → ∀ j, w = .inr j → False := by
      intro u v w I hkN hc t hp hI j hw
      rcases v with b | i
      · rcases u with a | i
        · subst hw; exact no_core_corner hP hr C hC hm hk hkN hc t hp hI
        · -- the two discs are `w` and `u`
          exact no_core_gap hP hr C hG hm hk hkN (hc.cyc C) t.cyc ((pos_cyc _ _ _).2 hp) (fun z => (hI z).trans (inner_cyc _ _ _ _).symm) hw rfl
      · exact no_core_gap hP hr C hG hm hk hkN hc t hp hI rfl hw
    have hp1 := (pos_cyc (P := P) _ _ _).2 hp
    have hc : IsCore C leaves k {z | C.Within u v w S z} u v w := hcore
    have hI1 := fun z => (hI z).trans (inner_cyc (P := P) _ _ _ _).symm
    rcases hd with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · exact key hkN (hc.cyc C) t.cyc hp1 hI1 j hj
    · exact key hkN ((hc.cyc C).cyc C) t.cyc.cyc ((pos_cyc _ _ _).2 hp1) (fun z => (hI1 z).trans (inner_cyc _ _ _ _).symm) j hj
    · exact key hkN hc t hp hI j hj
  · -- the region between the three sides
    push Not at hd
    rcases u with a | i
    swap; · exact hd.1 i rfl
    rcases v with b | i
    swap; · exact hd.2.1 i rfl
    rcases w with c | i
    swap; · exact hd.2.2 i rfl
    have next : ∀ {a b : Fin 3}, C.Adj (.inl a) (.inl b) → S (.inl a) (.inl b) → b = a + 1 := fun {a b} h hab => by
      rcases fin3_ne_cases (C.adj_iff.1 h) with e | e
      · exact e
      · exact absurd hab (hO ⟨b, by rw [e], rfl⟩)
    obtain rfl := next hS.uv ((hS.bounds hS.uv).2 (Or.inl ⟨rfl, rfl⟩)).1
    obtain rfl := next hS.vw ((hS.bounds hS.vw).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))).1
    have hW := C.whole_region
    -- the two regions have the same boundary
    have hbd : ∀ x y : Node m, ((x = .inl a ∧ y = .inl (a + 1)) ∨ (x = .inl (a + 1) ∧ y = .inl (a + 1 + 1)) ∨ (x = .inl (a + 1 + 1) ∧ y = .inl a)) ↔
        ((x = .inl 0 ∧ y = .inl 1) ∨ (x = .inl 1 ∧ y = .inl 2) ∨ (x = .inl 2 ∧ y = .inl 0)) := by
      have dec : ∀ a x y : Fin 3, ((x = a ∧ y = a + 1) ∨ (x = a + 1 ∧ y = a + 1 + 1) ∨ (x = a + 1 + 1 ∧ y = a)) ↔
        ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)) := by decide
      rintro (x | i) (y | j)
      · simpa using dec a x y
      all_goals simp
    have heq : ∀ x y, C.Adj x y → (S x y ↔ ¬ IsOuter x y) := by
      refine (C.eq_or_compl hS.faceSet hW.faceSet fun {x y} h => ?_).elim (fun h x y hxy => h hxy) fun h => ?_
      · have h1 := hS.bounds h
        have h2 := hS.bounds (C.symm h)
        rw [hbd, ← hW.bounds h] at h1
        rw [hbd, ← hW.bounds (C.symm h)] at h2
        exact ContactSurface.same_jump h1 h2
      · have h1 := ((hS.bounds hS.uv).2 (Or.inl ⟨rfl, rfl⟩)).1
        exact absurd (hsub _ _ hS.uv h1) ((h hS.uv).1 h1)
    have h3 : ∀ a s : Fin 3, s = a ∨ s = a + 1 ∨ s = a + 1 + 1 := by decide
    refine no_core_whole hP hr C hT hm hk hkN (fun o ho => hcore o ?_) (fun s => ?_) fun i => ?_
    · rw [ho]
      ext z
      rcases z with s | i
      · simpa using h3 a s
      · simp
    · rintro ⟨g0, g1, g2, -⟩
      rcases h3 a s with rfl | rfl | rfl
      · exact g0 rfl
      · exact g1 rfl
      · exact g2 rfl
    · obtain ⟨y, hy⟩ := C.exists_adj (.inr i)
      exact ⟨by simp, by simp, by simp, y, hy, (heq _ _ hy).2 fun ⟨s, h, _⟩ => by simp at h⟩

end Cores

end Malfatti
