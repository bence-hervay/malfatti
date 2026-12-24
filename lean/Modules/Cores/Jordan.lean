import Modules.Cores.Homology
import Modules.Cores.Surface

/-!
# Every simple polygon bounds a region

* `Surface.neighbours`: the faces around a node form one ring;
* `Surface.exists_potential`: every flow on the edges is the jump of a function on the faces;
* `bd p`: the flow of a closed polygon `p`; `eq_mul_bd`: every flow on the sides of a simple polygon is a multiple of it;
* `Surface.exists_region`: Jordan's theorem, every simple closed polygon is the boundary of a set of faces.
-/

namespace Malfatti

namespace Cores

namespace Surface

variable {ι : Type*} [Fintype ι] (G : Surface ι)

/-- The darts as a type. -/
abbrev Dart := {p : ι × ι // G.Adj p.1 p.2}

/-- The surface as a set of darts with a rotation and a reversal. -/
lemma rotation : Homology.Rotation (fun d : G.Dart => ⟨(d.1.2, G.third d.1.1 d.1.2), G.adj_third d.2⟩) (fun d : G.Dart => ⟨(d.1.2, d.1.1), G.symm d.2⟩) where
  rev _ := rfl
  rev_ne d h := G.ne d.2 (congrArg (fun e : G.Dart => e.1.2) h)
  next d := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact G.third_third d.2
    · simp only [G.third_third d.2, G.third_third' d.2]
  next_ne d h := G.ne d.2 (congrArg (fun e : G.Dart => e.1.1) h).symm
  conn S hS h1 h2 d := by
    obtain ⟨⟨⟨u, v⟩, huv⟩, hd⟩ := hS
    obtain ⟨h, h'⟩ := G.conn (fun x y => ∃ h : G.Adj x y, (⟨(x, y), h⟩ : G.Dart) ∈ S) (fun h ⟨_, h'⟩ => ⟨G.adj_third h, h1 _ h'⟩)
      (fun h ⟨_, h'⟩ => ⟨G.symm h, h2 _ h'⟩) huv ⟨huv, hd⟩ d.2
    exact h'

lemma card_dart [Fintype G.Dart] : Fintype.card G.Dart + 12 ≤ 6 * Fintype.card ι := by
  classical
  have := G.euler (Finset.univ.filter fun p => G.Adj p.1 p.2) (by simp)
  rwa [← Fintype.card_subtype] at this

lemma exists_dart : Nonempty G.Dart := by
  classical
  have := G.euler ∅ (by simp)
  have h : 0 < Fintype.card ι := by omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.1 h
  obtain ⟨v, hv⟩ := G.exists_adj u
  exact ⟨⟨(u, v), hv⟩⟩

variable {G}

/-- The neighbours of a node form one cycle: a property that is passed on to the next neighbour holds for all of them. Otherwise the node could be split into two, but
there are too few edges for one node more. -/
theorem neighbours {u : ι} {T : ι → Prop} (h : ∀ v, G.Adj u v → (T v ↔ T (G.third u v))) {v w : ι} (hv : G.Adj u v) (hw : G.Adj u w) (hT : T v) : T w := by
  classical
  by_contra hT'
  let q : G.Dart → Option ι := fun d => if d.1.1 = u ∧ T d.1.2 then none else some d.1.1
  have hs : Function.Surjective q := by
    rintro (_ | x)
    · exact ⟨⟨(u, v), hv⟩, by simp [q, hT]⟩
    · by_cases hx : x = u
      · subst hx; exact ⟨⟨(x, w), hw⟩, by simp [q, hT']⟩
      · obtain ⟨y, hy⟩ := G.exists_adj x
        exact ⟨⟨(x, y), hy⟩, by simp [q, hx]⟩
  have hq : ∀ d : G.Dart, q ⟨(d.1.1, G.third d.1.2 d.1.1), G.adj_third (G.symm d.2)⟩ = q d := by
    rintro ⟨⟨a, b⟩, hab⟩
    simp only [q]
    by_cases ha : a = u
    · subst ha
      have := h _ (G.adj_third (G.symm hab))
      rw [G.third_third (G.symm hab)] at this
      simp only [true_and, this]
    · simp [ha]
  have := (Homology.card_le_and G.rotation G.exists_dart.some hs hq).1
  have h2 := G.card_dart
  rw [Fintype.card_option] at this
  omega

/-- Every flow on the edges is the jump of a function on the faces. -/
theorem exists_potential {c : ι → ι → ℤ} (hc : IsFlow c) (hadj : ∀ x y, c x y ≠ 0 → G.Adj x y) :
    ∃ h : ι → ι → ℚ, (∀ {x y}, G.Adj x y → h y (G.third x y) = h x y) ∧ ∀ {x y}, G.Adj x y → (c x y : ℚ) = h x y - h y x := by
  classical
  have hs : Function.Surjective fun d : G.Dart => d.1.1 := fun x => by
    obtain ⟨y, hy⟩ := G.exists_adj x
    exact ⟨⟨(x, y), hy⟩, rfl⟩
  obtain ⟨h, h1, h2⟩ := (Homology.card_le_and G.rotation G.exists_dart.some hs fun _ => rfl).2 G.card_dart
    (fun d => (c d.1.1 d.1.2 : ℚ)) (fun d => by simp only [hc.swap d.1.1 d.1.2, Int.cast_neg]) (fun g => by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p : ι × ι => G.Adj p.1 p.2) (by simp) (fun p : ι × ι => g p.1 * (c p.1 p.2 : ℚ)),
        Finset.sum_filter_of_ne (fun p _ hp => hadj _ _ fun h0 => hp (by simp [h0])), Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x _ => ?_
      change ∑ y, g x * (c x y : ℚ) = 0
      rw [← Finset.mul_sum]
      have := hc.sum x
      rw [show ∑ y, (c x y : ℚ) = ((∑ y, c x y : ℤ) : ℚ) by push_cast; rfl, this]
      simp)
  refine ⟨fun x y => if hxy : G.Adj x y then h ⟨(x, y), hxy⟩ else 0, fun {x y} hxy => ?_, fun {x y} hxy => ?_⟩
  · simp only [hxy, G.adj_third hxy, dite_true]; exact h1 ⟨(x, y), hxy⟩
  · simp only [hxy, G.symm hxy, dite_true]; exact h2 ⟨(x, y), hxy⟩

end Surface

/-! ### Polygons -/

section Polygon

variable {ι : Type*}

/-- The darts along a path. -/
def arcs : List ι → List (ι × ι)
  | [] => []
  | [_] => []
  | a :: b :: l => (a, b) :: arcs (b :: l)

/-- The sides of a closed polygon. -/
def sides : List ι → List (ι × ι)
  | [] => []
  | a :: l => arcs (a :: l ++ [a])

open Classical in
/-- The flow along a dart. -/
noncomputable def arc (a b x y : ι) : ℤ := (if x = a ∧ y = b then 1 else 0) - if y = a ∧ x = b then 1 else 0

/-- The flow along a path. -/
noncomputable def chain : List ι → ι → ι → ℤ
  | [], _, _ => 0
  | [_], _, _ => 0
  | a :: b :: l, x, y => arc a b x y + chain (b :: l) x y

/-- The flow along a closed polygon. -/
noncomputable def bd : List ι → ι → ι → ℤ
  | [], _, _ => 0
  | a :: l, x, y => chain (a :: l ++ [a]) x y

lemma arc_swap (a b x y : ι) : arc a b y x = -arc a b x y := by simp [arc]

lemma arc_rev (a b x y : ι) : arc b a x y = -arc a b x y := by
  classical
  simp only [arc, and_comm (a := x = b), and_comm (a := y = b)]; ring

lemma arc_self {a b : ι} (h : a ≠ b) : arc a b a b = 1 := by simp [arc, h]

lemma arc_eq_zero {a b x y : ι} (h1 : (x, y) ≠ (a, b)) (h2 : (y, x) ≠ (a, b)) : arc a b x y = 0 := by
  simp only [ne_eq, Prod.mk.injEq] at h1 h2; simp [arc, h1, h2]

lemma chain_swap (l : List ι) (x y : ι) : chain l y x = -chain l x y := by
  induction l using arcs.induct with
  | case1 => simp [chain]
  | case2 => simp [chain]
  | case3 a b l ih => simp only [chain, ih, arc_swap a b x y]; ring

lemma bd_swap (p : List ι) (x y : ι) : bd p y x = -bd p x y := by
  cases p with
  | nil => simp [bd]
  | cons a l => exact chain_swap _ x y

lemma mem_of_mem_arcs {l : List ι} {x y : ι} (h : (x, y) ∈ arcs l) : x ∈ l ∧ y ∈ l.tail := by
  induction l using arcs.induct with
  | case1 => simp [arcs] at h
  | case2 => simp [arcs] at h
  | case3 a b l ih =>
    rcases List.mem_cons.1 h with h | h
    · simp only [Prod.mk.injEq] at h; simp [h.1, h.2]
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_of_mem_tail (ih h).2⟩

lemma mem_of_mem_sides {p : List ι} {x y : ι} (h : (x, y) ∈ sides p) : x ∈ p ∧ y ∈ p := by
  cases p with
  | nil => simp [sides] at h
  | cons a l => have := mem_of_mem_arcs h; simp at this ⊢; tauto

lemma chain_ne_zero {l : List ι} {x y : ι} (h : chain l x y ≠ 0) : (x, y) ∈ arcs l ∨ (y, x) ∈ arcs l := by
  induction l using arcs.induct with
  | case1 => simp [chain] at h
  | case2 => simp [chain] at h
  | case3 a b l ih =>
    by_contra hc
    simp only [arcs, List.mem_cons, not_or] at hc
    refine h ?_
    rw [chain, arc_eq_zero hc.1.1 hc.2.1, zero_add]
    by_contra h'
    exact (ih h').elim hc.1.2 hc.2.2

lemma bd_ne_zero {p : List ι} {x y : ι} (h : bd p x y ≠ 0) : (x, y) ∈ sides p ∨ (y, x) ∈ sides p := by
  cases p with
  | nil => simp [bd] at h
  | cons a l => exact chain_ne_zero h

lemma chain_append (l : List ι) (a : ι) (l' : List ι) (x y : ι) : chain (l ++ a :: l') x y = chain (l ++ [a]) x y + chain (a :: l') x y := by
  induction l using arcs.induct with
  | case1 => simp [chain]
  | case2 b => simp [chain]
  | case3 b c l ih => simp only [List.cons_append, chain] at ih ⊢; rw [ih]; ring

lemma arcs_append (l : List ι) (a : ι) (l' : List ι) : arcs (l ++ a :: l') = arcs (l ++ [a]) ++ arcs (a :: l') := by
  induction l using arcs.induct with
  | case1 => simp [arcs]
  | case2 b => simp [arcs]
  | case3 b c l ih => simp only [List.cons_append, arcs] at ih ⊢; rw [ih]

/-- Another first corner. -/
lemma bd_rotate (a : ι) (l : List ι) : bd (l ++ [a]) = bd (a :: l) := by
  funext x y
  cases l with
  | nil => rfl
  | cons b l =>
    change chain ((b :: l ++ [a]) ++ [b]) x y = arc a b x y + chain (b :: l ++ [a]) x y
    rw [List.append_assoc, show [a] ++ [b] = a :: [b] from rfl, chain_append]
    simp only [chain]; ring

lemma mem_sides_rotate (a : ι) (l : List ι) (d : ι × ι) : d ∈ sides (l ++ [a]) ↔ d ∈ sides (a :: l) := by
  cases l with
  | nil => rfl
  | cons b l =>
    change d ∈ arcs ((b :: l ++ [a]) ++ [b]) ↔ d ∈ (a, b) :: arcs (b :: l ++ [a])
    rw [List.append_assoc, show [a] ++ [b] = a :: [b] from rfl, arcs_append]
    simp only [arcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto

open Classical in
lemma chain_sum [Fintype ι] (a : ι) (l : List ι) (x : ι) :
    ∑ y, chain (a :: l) x y = (if x = a then 1 else 0) - if x = l.getLastD a then 1 else 0 := by
  induction l generalizing a with
  | nil =>
    change _ = (if x = a then (1 : ℤ) else 0) - if x = a then 1 else 0
    simp [chain]
  | cons b l ih =>
    simp only [chain, Finset.sum_add_distrib, ih, arc, Finset.sum_sub_distrib, ite_and, List.getLastD_cons]
    have h1 : ∑ y : ι, (if x = a then if y = b then (1 : ℤ) else 0 else 0) = if x = a then 1 else 0 := by split_ifs <;> simp
    have h2 : ∑ y : ι, (if y = a then if x = b then (1 : ℤ) else 0 else 0) = if x = b then 1 else 0 := by simp
    simp only [h1, h2]; ring

lemma bd_isFlow [Fintype ι] (p : List ι) : Surface.IsFlow (bd p) := by
  classical
  refine ⟨bd_swap p, fun x => ?_⟩
  cases p with
  | nil => simp [bd]
  | cons a l =>
    simp only [bd, List.cons_append, chain_sum]
    simp

/-- A simple path carries no flow. -/
lemma eq_zero_of_path [Fintype ι] {c : ι → ι → ℤ} (hc : Surface.IsFlow c) {l : List ι} (hl : l.Nodup)
    (h : ∀ x y, c x y ≠ 0 → (x, y) ∈ arcs l ∨ (y, x) ∈ arcs l) : ∀ x y, c x y = 0 := by
  induction l using arcs.induct with
  | case1 => intro x y; by_contra h'; simpa [arcs] using h x y h'
  | case2 => intro x y; by_contra h'; simpa [arcs] using h x y h'
  | case3 a b l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have hab : ∀ y, y ≠ b → c a y = 0 := by
      intro y hy
      by_contra h'
      rcases h a y h' with h1 | h1 <;> rcases List.mem_cons.1 h1 with h2 | h2
      · exact hy (Prod.mk.inj h2).2
      · exact ha (mem_of_mem_arcs h2).1
      · exact ha (by rw [(Prod.mk.inj h2).2]; exact List.mem_cons_self)
      · exact ha (List.mem_of_mem_tail (mem_of_mem_arcs h2).2)
    have h0 : c a b = 0 := by
      have := hc.sum a
      rwa [Finset.sum_eq_single b (fun y _ hy => hab y hy) (by simp)] at this
    refine ih hl' fun x y hxy => ?_
    rcases h x y hxy with h1 | h1 <;> rcases List.mem_cons.1 h1 with h2 | h2
    · rw [Prod.mk.injEq] at h2; rw [h2.1, h2.2] at hxy; exact absurd h0 hxy
    · exact Or.inl h2
    · rw [Prod.mk.injEq] at h2; rw [h2.1, h2.2, hc.swap a b, h0] at hxy; exact absurd rfl hxy
    · exact Or.inr h2

/-- A closed polygon with at least three different corners. -/
structure Simple (p : List ι) : Prop where
  nodup : p.Nodup
  three : 3 ≤ p.length

lemma Simple.rotate {a : ι} {l : List ι} (h : Simple (a :: l)) : Simple (l ++ [a]) :=
  ⟨by have := h.nodup; rw [List.nodup_append_comm]; exact this, by have := h.three; simp at this ⊢; omega⟩

/-- In a simple polygon `a, b, c, l` the side `a → b` does not come again. -/
lemma first_notMem {a b c : ι} {l : List ι} (h : (a :: b :: c :: l).Nodup) :
    (a, b) ∉ arcs (b :: c :: l ++ [a]) ∧ (b, a) ∉ arcs (b :: c :: l ++ [a]) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  obtain ⟨⟨hab, hac, hal⟩, ⟨hbc, hbl⟩, -⟩ := h
  constructor
  · intro h'
    have := (mem_of_mem_arcs h').2
    simp [Ne.symm hab, hbc, hbl] at this
  · intro h'
    simp only [List.cons_append, arcs, List.mem_cons, Prod.mk.injEq, true_and] at h'
    rcases h' with h' | h'
    · exact hac h'
    · have := (mem_of_mem_arcs h').1
      simp [hbc, hbl, Ne.symm hab] at this

/-- Along a simple path the flow is `1`. -/
lemma chain_eq_one {l : List ι} (hl : l.Nodup) {x y : ι} (h : (x, y) ∈ arcs l) : chain l x y = 1 := by
  induction l using arcs.induct with
  | case1 => simp [arcs] at h
  | case2 => simp [arcs] at h
  | case3 a b l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    rcases List.mem_cons.1 h with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have hne : x ≠ y := fun e => ha (e ▸ List.mem_cons_self)
      rw [chain, arc_self hne, add_eq_left]
      by_contra h'
      rcases chain_ne_zero h' with h2 | h2
      · exact ha (mem_of_mem_arcs h2).1
      · exact ha (List.mem_of_mem_tail (mem_of_mem_arcs h2).2)
    · rw [chain, ih hl' h1, add_eq_right]
      refine arc_eq_zero (fun e => ?_) (fun e => ?_)
      · exact ha ((Prod.mk.inj e).1 ▸ (mem_of_mem_arcs h1).1)
      · exact ha ((Prod.mk.inj e).1 ▸ List.mem_of_mem_tail (mem_of_mem_arcs h1).2)

lemma bd_eq_one {p : List ι} (hp : Simple p) {x y : ι} (h : (x, y) ∈ sides p) : bd p x y = 1 := by
  obtain ⟨hn, h3⟩ := hp
  match p, hn, h3, h with
  | a :: b :: c :: l, hn, _, h =>
    have hpath : (b :: c :: l ++ [a]).Nodup := by rw [List.nodup_append_comm]; exact hn
    obtain ⟨n1, n2⟩ := first_notMem hn
    simp only [bd, List.cons_append, chain]
    rcases List.mem_cons.1 h with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [arc_self (fun e => by simp [e] at hn), add_eq_left]
      by_contra h'
      exact (chain_ne_zero (l := y :: c :: (l ++ [x])) h').elim n1 n2
    · rw [show arc b c x y + chain (c :: (l ++ [a])) x y = 1 from chain_eq_one hpath h1, add_eq_right]
      exact arc_eq_zero (fun e => n1 (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h1)) (fun e => n2 (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h1))

lemma bd_eq_one_iff {p : List ι} (hp : Simple p) {x y : ι} : bd p x y = 1 ↔ (x, y) ∈ sides p := by
  refine ⟨fun h => ?_, bd_eq_one hp⟩
  rcases bd_ne_zero (p := p) (x := x) (y := y) (by rw [h]; decide) with h1 | h1
  · exact h1
  · have := bd_eq_one hp h1
    rw [bd_swap p x y, h] at this; omega

/-- A flow on the sides of a simple polygon is a multiple of the flow along the polygon. -/
lemma eq_mul_bd [Fintype ι] {c : ι → ι → ℤ} (hc : Surface.IsFlow c) {p : List ι} (hp : Simple p)
    (h : ∀ x y, c x y ≠ 0 → (x, y) ∈ sides p ∨ (y, x) ∈ sides p) : ∃ j : ℤ, ∀ x y, c x y = j * bd p x y := by
  obtain ⟨hn, h3⟩ := hp
  match p, hn, h3, h with
  | a :: b :: d :: l, hn, h3, h =>
    have hpath : (b :: d :: l ++ [a]).Nodup := by rw [List.nodup_append_comm]; exact hn
    have hb := bd_isFlow (a :: b :: d :: l)
    have h1 : bd (a :: b :: d :: l) a b = 1 := bd_eq_one ⟨hn, h3⟩ (by simp [sides, arcs])
    have key := eq_zero_of_path (c := fun x y => c x y - c a b * bd (a :: b :: d :: l) x y)
      ⟨fun x y => by simp only [hc.swap x y, hb.swap x y]; ring, fun x => by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc.sum, hb.sum]; simp⟩ hpath (fun x y hxy => ?_)
    · exact ⟨c a b, fun x y => sub_eq_zero.1 (key x y)⟩
    · have h2 : (x, y) ∈ sides (a :: b :: d :: l) ∨ (y, x) ∈ sides (a :: b :: d :: l) := by
        by_cases h' : c x y = 0
        · exact bd_ne_zero fun e => hxy (by rw [h', e]; ring)
        · exact h x y h'
      rcases h2 with h2 | h2 <;> rcases List.mem_cons.1 h2 with h4 | h4
      · rw [Prod.mk.injEq] at h4; rw [h4.1, h4.2, h1] at hxy; exact absurd (by ring) hxy
      · exact Or.inl h4
      · rw [Prod.mk.injEq] at h4; rw [h4.1, h4.2, hc.swap a b, hb.swap a b, h1] at hxy; exact absurd (by ring) hxy
      · exact Or.inr h4

end Polygon

/-! ### Regions -/

namespace Surface

variable {ι : Type*} [Fintype ι] {G : Surface ι}

/-- `S` is the set of the faces on the left of the closed polygon `p`. -/
structure IsRegion (G : Surface ι) (p : List ι) (S : Set (ι × ι)) : Prop where
  faces : G.IsFaces S
  jump : ∀ x y, jump S x y = bd p x y

/-- **Jordan's theorem**: every simple closed polygon is the boundary of a region. -/
theorem exists_region {p : List ι} (hp : Simple p) (hadj : ∀ x y, (x, y) ∈ sides p → G.Adj x y) : ∃ S, G.IsRegion p S := by
  have hsupp : ∀ x y, bd p x y ≠ 0 → G.Adj x y := fun x y h => (bd_ne_zero h).elim (hadj x y) fun h => G.symm (hadj y x h)
  obtain ⟨h, h1, h2⟩ := G.exists_potential (bd_isFlow p) hsupp
  obtain ⟨a, b, hab⟩ : ∃ a b, (a, b) ∈ sides p := by
    obtain ⟨-, h3⟩ := hp
    match p, h3 with
    | a :: b :: l, _ => exact ⟨a, b, by simp [sides, arcs]⟩
  have hone : bd p a b = 1 := bd_eq_one hp hab
  have hba : h b a = h a b - 1 := by have := h2 (hadj a b hab); rw [hone] at this; push_cast at this; linarith
  let S : Set (ι × ι) := {d | G.Adj d.1 d.2 ∧ h a b ≤ h d.1 d.2}
  have hS : G.IsFaces S := ⟨fun h => h.1, fun {u v} hd => ⟨G.adj_third hd.1, by have := h1 hd.1; simp only at hd ⊢; rw [this]; exact hd.2⟩⟩
  refine ⟨S, hS, ?_⟩
  have hsub : ∀ x y, jump S x y ≠ 0 → bd p x y ≠ 0 := by
    intro x y hxy h0
    have ha := jump_ne_zero hS hxy
    have := h2 ha
    rw [h0] at this
    have e : h x y = h y x := by push_cast at this; linarith
    exact hxy (jump_eq_zero.2 ⟨fun hd => ⟨G.symm ha, by simp only; rw [← e]; exact hd.2⟩, fun hd => ⟨ha, by simp only; rw [e]; exact hd.2⟩⟩)
  obtain ⟨j, hj⟩ := eq_mul_bd (jump_isFlow hS) hp fun x y hxy => bd_ne_zero (hsub x y hxy)
  have h1 : jump S a b = 1 := jump_eq_one.2 ⟨⟨hadj a b hab, le_refl (h a b)⟩, fun hd => by have := hd.2; simp only at this; linarith⟩
  have := hj a b
  rw [h1, hone] at this
  intro x y
  rw [hj x y, show j = 1 by omega, one_mul]

end Surface

end Cores

end Malfatti
