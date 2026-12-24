import Modules.Cores.Dissection
import Checker.Enumerate

/-!
# The search follows a dissection

`Valid`: a state of the search describes a dissection of the region `S`. The number `k + 3` is the number of core nodes of `S`.

* `Valid.exists_step`: one of the next states is valid again, with a smaller `load`;
* `Valid.exists_leaf`: the search finds a core that describes a dissection of `S` into triangles;
* `exists_leaf`: the same from the start.
-/

namespace Malfatti

namespace Cores

open Surface Enumerate

/-! ### Bits -/

/-- The number `A` has the bits of the joined pairs. -/
def Mask (W : ℕ) (E : List (ℕ × ℕ)) (A : ℕ) : Prop := ∀ x < W, ∀ y < W, (A.testBit (W * x + y) = true ↔ Joined E x y)

lemma index_inj {W x y u v : ℕ} (hy : y < W) (hv : v < W) : W * x + y = W * u + v ↔ x = u ∧ y = v := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have hW : 0 < W := by omega
  have h1 : (W * x + y) / W = x := by rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hy, add_zero]
  have h2 : (W * u + v) / W = u := by rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hv, add_zero]
  have : x = u := by rw [← h1, ← h2, h]
  subst this
  exact ⟨rfl, by omega⟩

lemma testBit_pair {W x y u v : ℕ} (hx : x < W) (hy : y < W) (hv : v < W) :
    (pair W x y).testBit (W * u + v) = true ↔ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  simp only [pair, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, index_inj hy hv, index_inj hx hv]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2]

lemma Mask.add {W A x y : ℕ} {E : List (ℕ × ℕ)} (h : Mask W E A) (hx : x < W) (hy : y < W) : Mask W ((x, y) :: E) (A ||| pair W x y) := by
  intro u hu v hv
  rw [Nat.testBit_or, Bool.or_eq_true, h u hu v hv, testBit_pair hx hy hv]
  simp only [Joined, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ((h | h | h) | h | h) <;> tauto
  · rintro ((h | h) | (h | h) | h) <;> tauto

/-- The test of the search for a new edge `x - y` succeeds. -/
lemma fits_eq_true {W A x y v : ℕ} {E : List (ℕ × ℕ)} {l : List ℕ} (h : Mask W E A) (hx : x < W) (hy : y < W) (h1 : l ≠ [] → ¬ Joined E x y)
    (h2 : l ≠ [] → ∀ u < W, Joined E x u → Joined E y u → u = v ∨ l = [u]) : fits W A x y (2 ^ v) l = true := by
  cases l with
  | nil => rfl
  | cons z l =>
    replace h1 := h1 (by simp)
    replace h2 := h2 (by simp)
    simp only [fits, Bool.and_eq_true, Nat.beq_eq]
    constructor
    · refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : y = i
      · subst hi
        have : A.testBit (W * x + y) = false := by rw [Bool.eq_false_iff]; exact fun h' => h1 ((h x hx y hy).1 h')
        rw [this, Bool.false_and]
      · simp [hi]
    · refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      by_cases hi : i < W
      · by_cases hxi : A.testBit (W * x + i) = true
        · by_cases hyi : A.testBit (W * y + i) = true
          · have : (2 ^ v ||| single (z :: l)).testBit i = true := by
              rw [Nat.testBit_or, Bool.or_eq_true]
              rcases h2 i hi ((h x hx i hi).1 hxi) ((h y hy i hi).1 hyi) with h3 | h3
              · left; rw [h3]; exact Nat.testBit_two_pow_self
              · right; rw [h3]; exact Nat.testBit_two_pow_self
            rw [this, Bool.or_true]
          · rw [Bool.not_eq_true] at hyi; simp [hyi]
        · rw [Bool.not_eq_true] at hxi; simp [hxi]
      · simp [hi]

/-! ### States -/

/-- The face as a polygon. -/
def tri (t : ℕ × ℕ × ℕ) : List ℕ := [t.1, t.2.1, t.2.2]

/-- All polygons of a state. -/
def polygons (s : State) : List (List ℕ) := s.todo ++ s.faces.map tri

/-- An upper bound for the number of steps that remain. -/
def load (k : ℕ) (s : State) : ℕ := 2 * (k + 3 - s.next) + (s.todo.map fun P => P.length - 2).sum

section part

variable {W x y : ℕ} {l : List ℕ} {s : State}

lemma part_next : (part W x y l s).next = s.next := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

lemma part_edges (h : l ≠ []) : (part W x y l s).edges = (x, y) :: s.edges := by
  match l, h with
  | [_], _ => rfl
  | _ :: _ :: _, _ => rfl

lemma part_adj (h : l ≠ []) : (part W x y l s).adj = s.adj ||| pair W x y := by
  match l, h with
  | [_], _ => rfl
  | _ :: _ :: _, _ => rfl

lemma part_polygons (h : l ≠ []) : (polygons (part W x y l s)).Perm ((x :: y :: l) :: polygons s) := by
  match l, h with
  | [z], _ => exact List.perm_middle
  | z :: t :: l, _ => exact List.Perm.refl _

lemma part_four (h : ∀ P ∈ s.todo, 4 ≤ P.length) : ∀ P ∈ (part W x y l s).todo, 4 ≤ P.length := by
  match l with
  | [] => exact h
  | [_] => exact h
  | z :: t :: l =>
    intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · simp
    · exact h P hP

lemma part_load : ((part W x y l s).todo.map fun P => P.length - 2).sum ≤ (s.todo.map fun P => P.length - 2).sum + l.length := by
  match l with
  | [] => simp [part]
  | [_] => simp [part]
  | z :: t :: l => simp [part]; omega

end part

lemma mem_corners {W a b w : ℕ} {s : State} {l₂ : List ℕ} (m l₁ : List ℕ)
    (h : (fits W s.adj a w (2 ^ b) l₂ && fits W s.adj w b (2 ^ a) (l₁ ++ m)) = true) :
    part W w b (l₁ ++ m) (part W a w l₂ ⟨s.next, s.adj, s.edges, (a, b, w) :: s.faces, s.todo⟩) ∈ corners W a b s l₁ (m ++ w :: l₂) := by
  induction m generalizing l₁ with
  | nil =>
    rw [List.append_nil] at h ⊢
    rw [List.nil_append, corners, h, Bool.cond_true]
    exact List.mem_cons_self
  | cons c m ih =>
    have := ih (l₁ ++ [c]) (by rwa [List.append_assoc])
    rw [List.append_assoc, List.singleton_append] at this
    rw [List.cons_append, corners]
    cases hc : (fits W s.adj a c (2 ^ b) (m ++ w :: l₂) && fits W s.adj c b (2 ^ a) l₁)
    · rw [Bool.cond_false]; exact this
    · rw [Bool.cond_true]; exact List.mem_cons_of_mem _ this

variable {ι : Type*} [Fintype ι] {G : Surface ι} {S R T : Set (ι × ι)} {f : ℕ → ι} {n : ℕ} {E : List (ℕ × ℕ)} {Q : List (List ℕ × Set (ι × ι))}

/-! ### One step for a dissection -/

namespace Dissection

lemma le_ncard (D : Dissection G S f n E Q) : n ≤ (G.coreNodes S).ncard := by
  have h1 : (f '' Set.Iio n).ncard = n := by
    have : Set.InjOn f (Set.Iio n) := fun a ha b hb e => D.inj a ha b hb e
    rw [this.ncard_image, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  rw [← h1]
  exact Set.ncard_le_ncard (by rintro _ ⟨a, ha, rfl⟩; exact D.core a ha) (Set.toFinite _)

/-- The new edges of the face `a, b, w` run through the polygon `a, b, l₁, w, l₂`, or are sides. -/
lemma inside {a b w : ℕ} {l₁ l₂ : List ℕ} (D : Dissection G S f n E ((a :: b :: (l₁ ++ w :: l₂), R) :: Q)) (hT : G.SubTriangle S (f a) (f b) (f w) T) :
    ((f b, f w) ∈ R ∧ (f w, f a) ∈ R) ∧ (l₁ ≠ [] → (f w, f b) ∈ R) ∧ (l₂ ≠ [] → (f a, f w) ∈ R) := by
  have hq : (a :: b :: (l₁ ++ w :: l₂), R) ∈ (a :: b :: (l₁ ++ w :: l₂), R) :: Q := List.mem_cons_self
  have hP := D.piece _ hq
  have h0 := D.of_side hq (x := a) (y := b) List.mem_cons_self
  have h1 := (hT.region.mem_sides hT.simple).1 (mem_sides_triangle.2 (Or.inl ⟨rfl, rfl⟩))
  have h2 := (hT.region.mem_sides hT.simple).1 (mem_sides_triangle.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h3 := (hT.region.mem_sides hT.simple).1 (mem_sides_triangle.2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hTR := D.triangle_subset hq hT ⟨_, h1.1, h0.1⟩
  have hnd := hP.simple.nodup
  have side : ∀ s ∈ a :: b :: (l₁ ++ w :: l₂), ∀ t ∈ a :: b :: (l₁ ++ w :: l₂), (f s, f t) ∈ R → (f t, f s) ∉ R → (s, t) ∈ sides (a :: b :: (l₁ ++ w :: l₂)) :=
    fun s hs t ht h h' => mem_sides_of_map (D.injOn hq) hs ht ((hP.region.mem_sides (D.simple_map hq)).2 ⟨h, h'⟩)
  refine ⟨⟨hTR h2.1, hTR h3.1⟩, fun hl => ?_, fun hl => ?_⟩
  · by_contra h
    have := after_second hnd (side b (by simp) w (by simp) (hTR h2.1) h)
    cases l₁ with
    | nil => exact hl rfl
    | cons c l₁ =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at this
      subst this
      simp at hnd
  · by_contra h
    exact hl (before_first (l₁ := b :: l₁) hnd (side w (by simp) a (by simp) (hTR h3.1) h))

/-- The polygon `a, w, l₂` is cut off. -/
lemma right {a b w : ℕ} {l₁ l₂ : List ℕ} (D : Dissection G S f n E ((a :: b :: (l₁ ++ w :: l₂), R) :: Q)) (hT : G.SubTriangle S (f a) (f b) (f w) T)
    (h2 : l₂ ≠ []) : ∃ R₁ R₂, Dissection G S f n ((a, w) :: E) ((a :: b :: (l₁ ++ [w]), R₁) :: (a :: w :: l₂, R₂) :: Q) := by
  obtain ⟨⟨-, i1⟩, -, i2⟩ := D.inside hT
  obtain ⟨L, hL⟩ := chord (l₁ := b :: l₁) D (by simp) h2 (i2 h2) i1 (Or.inl rfl)
  exact ⟨L, _, hL.rotate⟩

/-- The polygon `w, b, l₁` is cut off. -/
lemma left {a b w : ℕ} {l₁ : List ℕ} (D : Dissection G S f n E ((a :: b :: (l₁ ++ [w]), R) :: Q)) (hT : G.SubTriangle S (f a) (f b) (f w) T)
    (h1 : l₁ ≠ []) : ∃ R₁ R₂, Dissection G S f n ((w, b) :: E) ((w :: b :: l₁, R₁) :: ([a, b, w], R₂) :: Q) := by
  obtain ⟨⟨i1, -⟩, i2, -⟩ := D.inside hT
  have D' := D.rotate
  rw [show b :: (l₁ ++ [w]) ++ [a] = b :: l₁ ++ w :: [a] by simp] at D'
  obtain ⟨L, hL⟩ := D'.chord h1 (by simp) i1 (i2 h1) (e := (w, b)) (Or.inr rfl)
  exact ⟨L, _, ((hL.perm (List.Perm.swap _ _ _)).rotate.rotate).perm (List.Perm.swap _ _ _)⟩

/-- A corner `w` as the third node of the face on `a → b`: the search accepts it, and the new state describes a dissection. -/
theorem exists_corner {k a b w : ℕ} {l₁ l₂ : List ℕ} {s : State} (D : Dissection G S f s.next s.edges ((a :: b :: (l₁ ++ w :: l₂), R) :: Q))
    (hT : G.SubTriangle S (f a) (f b) (f w) T) (hl : 4 ≤ (a :: b :: (l₁ ++ w :: l₂)).length) (hm : Mask (k + 3) s.edges s.adj) (hn : s.next ≤ k + 3)
    (hQ : (Q.map Prod.fst).Perm (polygons s)) :
    (fits (k + 3) s.adj a w (2 ^ b) l₂ && fits (k + 3) s.adj w b (2 ^ a) l₁) = true ∧
    ∃ Q', Dissection G S f s.next (part (k + 3) w b l₁ (part (k + 3) a w l₂ ⟨s.next, s.adj, s.edges, (a, b, w) :: s.faces, s.todo⟩)).edges Q' ∧
      (Q'.map Prod.fst).Perm (polygons (part (k + 3) w b l₁ (part (k + 3) a w l₂ ⟨s.next, s.adj, s.edges, (a, b, w) :: s.faces, s.todo⟩))) := by
  have hP := D.piece _ List.mem_cons_self
  have ha : a < s.next := hP.lt a (by simp)
  have hb : b < s.next := hP.lt b (by simp)
  have hw : w < s.next := hP.lt w (by simp)
  obtain ⟨⟨i1, i2⟩, i3, i4⟩ := D.inside hT
  have nj1 : l₂ ≠ [] → ¬ Joined s.edges a w := fun h hj => (D.joined hj).2.2.2 _ List.mem_cons_self ⟨i4 h, i2⟩
  have nj2 : l₁ ≠ [] → ¬ Joined s.edges w b := fun h hj => (D.joined hj).2.2.2 _ List.mem_cons_self ⟨i3 h, i1⟩
  have lt : ∀ {x u}, Joined s.edges x u → u < s.next := fun h => (D.joined h).2.1
  -- the tests follow from the new dissection
  have test : ∀ {E' : List (ℕ × ℕ)} {Q' : List (List ℕ × Set (ι × ι))}, s.edges ⊆ E' → Dissection G S f s.next E' Q' →
      (l₂ ≠ [] → ∃ R', (a :: w :: l₂, R') ∈ Q') → (l₁ ≠ [] → ∃ R', (w :: b :: l₁, R') ∈ Q') →
      (fits (k + 3) s.adj a w (2 ^ b) l₂ && fits (k + 3) s.adj w b (2 ^ a) l₁) = true := by
    intro E' Q' hE D' h2 h1
    rw [Bool.and_eq_true]
    constructor
    · refine fits_eq_true hm (by omega) (by omega) nj1 fun h u _ j1 j2 => ?_
      obtain ⟨R', hR'⟩ := h2 h
      exact D'.common_neighbour hR' hT.rotate.rotate hb (j1.mono hE) (j2.mono hE)
    · refine fits_eq_true hm (by omega) (by omega) nj2 fun h u _ j1 j2 => ?_
      obtain ⟨R', hR'⟩ := h1 h
      exact D'.common_neighbour hR' hT.rotate ha (j1.mono hE) (j2.mono hE)
  have p0 : ∀ L : List (List ℕ), (L.Perm (Q.map Prod.fst)) → ([a, b, w] :: L).Perm (polygons ⟨s.next, s.adj, s.edges, (a, b, w) :: s.faces, s.todo⟩) := by
    intro L hL
    exact ((hL.trans hQ).cons _).trans List.perm_middle.symm
  by_cases h1 : l₁ = [] <;> by_cases h2 : l₂ = []
  · subst h1 h2; simp at hl
  · subst h1
    obtain ⟨R₁, R₂, D'⟩ := D.right hT h2
    refine ⟨test (fun e he => List.mem_cons_of_mem _ he) D' (fun _ => ⟨R₂, by simp⟩) (fun h => absurd rfl h),
      ([a, b, w], R₁) :: (a :: w :: l₂, R₂) :: Q, ?_, ?_⟩
    · change Dissection G S f s.next (part (k + 3) a w l₂ _).edges _
      rw [part_edges h2]; exact D'
    · change List.Perm _ (polygons (part (k + 3) a w l₂ _))
      refine List.Perm.trans ?_ (part_polygons h2).symm
      exact (List.Perm.swap _ _ _).trans ((p0 _ (List.Perm.refl _)).cons _)
  · subst h2
    obtain ⟨R₁, R₂, D'⟩ := D.left hT h1
    refine ⟨test (fun e he => List.mem_cons_of_mem _ he) D' (fun h => absurd rfl h) (fun _ => ⟨R₁, by simp⟩),
      (w :: b :: l₁, R₁) :: ([a, b, w], R₂) :: Q, ?_, ?_⟩
    · rw [part_edges h1]; exact D'
    · refine List.Perm.trans ?_ (part_polygons h1).symm
      exact (p0 _ (List.Perm.refl _)).cons _
  · obtain ⟨R₁, R₂, D₁⟩ := D.right hT h2
    obtain ⟨R₃, R₄, D'⟩ := D₁.left hT h1
    refine ⟨test (fun e he => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) D' (fun _ => ⟨R₂, by simp⟩) (fun _ => ⟨R₃, by simp⟩),
      (w :: b :: l₁, R₃) :: ([a, b, w], R₄) :: (a :: w :: l₂, R₂) :: Q, ?_, ?_⟩
    · rw [part_edges h1, part_edges h2]; exact D'
    · refine List.Perm.trans ?_ (part_polygons h1).symm
      refine List.Perm.cons _ (List.Perm.trans ?_ (part_polygons h2).symm)
      exact (List.Perm.swap _ _ _).trans ((p0 _ (List.Perm.refl _)).cons _)

end Dissection

/-! ### Valid states -/

/-- The state `s` describes the dissection `Q`, with the names `f`. -/
structure Valid (G : Surface ι) (S : Set (ι × ι)) (k : ℕ) (s : State) (f : ℕ → ι) (Q : List (List ℕ × Set (ι × ι))) : Prop where
  dissection : Dissection G S f s.next s.edges Q
  polygons : (Q.map Prod.fst).Perm (polygons s)
  four : ∀ P ∈ s.todo, 4 ≤ P.length
  mask : Mask (k + 3) s.edges s.adj

omit [Fintype ι] in
/-- Take one polygon out of the list. -/
lemma exists_perm_cons {P : List ℕ} {L : List (List ℕ)} (h : (Q.map Prod.fst).Perm (P :: L)) :
    ∃ R Q', Q.Perm ((P, R) :: Q') ∧ (Q'.map Prod.fst).Perm L := by
  classical
  obtain ⟨⟨P', R⟩, hq, rfl⟩ := List.mem_map.1 (h.mem_iff.2 List.mem_cons_self)
  have h1 := List.perm_cons_erase hq
  exact ⟨R, _, h1, ((h1.map Prod.fst).symm.trans h).cons_inv⟩

/-- **One step**: one of the next states is valid. -/
theorem Valid.exists_step {k : ℕ} (hk : (G.coreNodes S).ncard = k + 3) (hface : ∀ d ∈ S, ∃ x y z R, G.SubTriangle S x y z R ∧ d ∈ R) {s : State}
    (V : Valid G S k s f Q) (h : s.todo ≠ []) :
    ∃ s' ∈ step k s, ∃ f' Q', (∀ i < s.next, f' i = f i) ∧ s.next ≤ s'.next ∧ Valid G S k s' f' Q' ∧ load k s' < load k s := by
  obtain ⟨next, adj, edges, faces, todo⟩ := s
  match todo, h with
  | P :: todo, _ =>
  obtain ⟨D, hpol, hfour, hm⟩ := V
  simp only at D hfour hm
  have h4 : 4 ≤ P.length := hfour P List.mem_cons_self
  match P, h4 with
  | a :: b :: l, h4 =>
  obtain ⟨R, Q₀, hp1, hp2⟩ := exists_perm_cons hpol
  replace D := D.perm hp1
  have hq : (a :: b :: l, R) ∈ (a :: b :: l, R) :: Q₀ := List.mem_cons_self
  have hP := D.piece _ hq
  have ha : a < next := hP.lt a (by simp)
  have hb : b < next := hP.lt b (by simp)
  have hn : next ≤ k + 3 := hk ▸ D.le_ncard
  have hab := D.of_side hq (x := a) (y := b) List.mem_cons_self
  obtain ⟨w, hw, T, hT⟩ := exists_core_face (D.region.ne_darts D.simple) D.region.subset_darts (D.core a ha) (D.core b hb) (hface _ (hP.subset hab.1))
  by_cases hold : ∃ i < next, f i = w
  · -- a corner of the polygon
    obtain ⟨c, hc, rfl⟩ := hold
    have h1 := (hT.region.mem_sides hT.simple).1 (mem_sides_triangle.2 (Or.inl ⟨rfl, rfl⟩))
    have h2 := (hT.region.mem_sides hT.simple).1 (mem_sides_triangle.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hcP : c ∈ a :: b :: l := D.corner hq hc (Or.inr (D.triangle_subset hq hT ⟨_, h1.1, hab.1⟩ h2.1))
    have hs := simple_triangle.1 hT.simple
    have hcl : c ∈ l := by
      rcases List.mem_cons.1 hcP with rfl | hcP
      · exact absurd rfl hs.2.2
      rcases List.mem_cons.1 hcP with rfl | hcP
      · exact absurd rfl hs.2.1
      · exact hcP
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hcl
    obtain ⟨hfit, Q', D', hQ'⟩ := Dissection.exists_corner (s := ⟨next, adj, edges, faces, todo⟩) D hT h4 hm hn hp2
    have hmem := mem_corners (W := k + 3) (a := a) (b := b) (w := c) (s := ⟨next, adj, edges, faces, todo⟩) (l₂ := l₂) l₁ [] hfit
    rw [List.nil_append] at hmem
    refine ⟨_, ?_, f, Q', fun _ _ => rfl, ?_, ⟨?_, hQ', ?_, ?_⟩, ?_⟩
    · simp only [step]
      cases Nat.blt next (k + 3)
      · rw [Bool.cond_false]; exact hmem
      · rw [Bool.cond_true]; exact List.mem_cons_of_mem _ hmem
    · rw [part_next, part_next]
    · rw [part_next, part_next]; exact D'
    · exact part_four (part_four fun P hP => hfour P (List.mem_cons_of_mem _ hP))
    · have hc' : c < k + 3 := by omega
      have ha' : a < k + 3 := by omega
      have hb' : b < k + 3 := by omega
      by_cases h1 : l₁ = [] <;> by_cases h2 : l₂ = []
      · subst h1 h2; exact hm
      · subst h1
        change Mask _ (part (k + 3) a c l₂ _).edges (part (k + 3) a c l₂ _).adj
        rw [part_edges h2, part_adj h2]; exact hm.add ha' hc'
      · subst h2; rw [part_edges h1, part_adj h1]; exact hm.add hc' hb'
      · rw [part_edges h1, part_adj h1, part_edges h2, part_adj h2]; exact (hm.add ha' hc').add hc' hb'
    · have e1 := part_load (W := k + 3) (x := c) (y := b) (l := l₁) (s := part (k + 3) a c l₂ ⟨next, adj, edges, (a, b, c) :: faces, todo⟩)
      have e2 := part_load (W := k + 3) (x := a) (y := c) (l := l₂) (s := ⟨next, adj, edges, (a, b, c) :: faces, todo⟩)
      simp only [load, part_next, List.map_cons, List.sum_cons, List.length_cons, List.length_append] at e1 e2 ⊢
      omega
  · -- a new node
    push Not at hold
    obtain ⟨f', hf', D'⟩ := D.insert hw hold hT
    have hn' : next + 1 ≤ k + 3 := hk ▸ D'.le_ncard
    refine ⟨Enumerate.insert (k + 3) a b l ⟨next, adj, edges, faces, todo⟩, ?_, f', _, hf', by simp [Enumerate.insert], ⟨D', ?_, ?_, ?_⟩, ?_⟩
    · simp only [step]
      rw [show Nat.blt next (k + 3) = true from Nat.ble_eq_true_of_le hn', Bool.cond_true]
      exact List.mem_cons_self
    · refine List.Perm.trans ((List.Perm.swap _ _ _).trans (((hp2.cons _).trans ?_).cons _)) (List.Perm.refl _)
      exact List.perm_middle.symm
    · intro P hP
      rcases List.mem_cons.1 hP with rfl | hP
      · simp at h4 ⊢; omega
      · exact hfour P (List.mem_cons_of_mem _ hP)
    · have := (hm.add (x := b) (y := next) (by omega) (by omega)).add (x := a) (y := next) (by omega) (by omega)
      simp only [Enumerate.insert]
      rwa [Nat.or_assoc, Nat.or_comm (pair (k + 3) a next), ← Nat.or_assoc]
    · simp only [load, Enumerate.insert, List.map_cons, List.sum_cons, List.length_cons]
      simp only [List.length_cons] at h4
      omega

/-- **The search finds the core**, as a dissection into triangles. -/
theorem Valid.exists_leaf {k : ℕ} (hk : (G.coreNodes S).ncard = k + 3) (hface : ∀ d ∈ S, ∃ x y z R, G.SubTriangle S x y z R ∧ d ∈ R) {s : State}
    (V : Valid G S k s f Q) (h4 : 4 ≤ s.next) {m : ℕ} (hm : load k s < m) :
    ∃ L ∈ run k m s, L.k = k ∧ ∃ f' Q', (∀ i < s.next, f' i = f i) ∧ Dissection G S f' (k + 3) L.edges Q' ∧ (Q'.map Prod.fst).Perm (L.faces.map tri) := by
  induction m generalizing s f Q with
  | zero => omega
  | succ m ih =>
    rw [run]
    cases htodo : s.todo with
    | cons P l =>
      obtain ⟨s', hs', f', Q', hf', hn', V', hl⟩ := V.exists_step hk hface (by rw [htodo]; simp)
      obtain ⟨L, hL, e, f'', Q'', hf'', D, hp⟩ := ih V' (by omega) (by omega)
      exact ⟨L, List.mem_flatMap.2 ⟨s', hs', hL⟩, e, f'', Q'', fun i hi => by rw [hf'' i (by omega), hf' i hi], D, hp⟩
    | nil =>
      have D := V.dissection
      have hp := V.polygons
      rw [Cores.polygons, htodo, List.nil_append] at hp
      have hnext : s.next = k + 3 := by
        refine le_antisymm (hk ▸ D.le_ncard) ?_
        rw [← hk]
        have hsub : G.coreNodes S ⊆ f '' Set.Iio s.next := by
          intro z hz
          obtain ⟨y, hy⟩ := hz.1
          obtain ⟨q, hq, hd⟩ := D.cover _ hy
          have hP := D.piece q hq
          obtain ⟨t, ht, e⟩ := List.mem_map.1 (hp.mem_iff.1 (List.mem_map.2 ⟨q, hq, rfl⟩))
          have hT : G.SubTriangle S (f t.1) (f t.2.1) (f t.2.2) q.2 :=
            ⟨by have := D.simple_map hq; rw [← e] at this; exact this, by have := hP.region; rw [← e] at this; exact this, hP.subset, hP.ne (by omega)⟩
          obtain ⟨a, ha, e⟩ := List.mem_map.1 (show z ∈ (tri t).map f from hT.corner hz (Or.inl hd))
          exact ⟨a, hP.lt a (by rwa [‹tri t = q.1›] at ha), e⟩
        refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_image_le (Set.finite_Iio _)).trans ?_)
        rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
      simp only
      rw [hnext, Nat.beq_refl, Bool.cond_true]
      exact ⟨_, List.mem_singleton.2 rfl, rfl, f, Q, fun _ _ => rfl, hnext ▸ D, hp⟩

end Cores

end Malfatti
