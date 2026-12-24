import Modules.Cores.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sets of faces of a surface

A set of faces is given by its darts: `(u, v) ∈ S` if the face on the left of `u → v` belongs to it (`IsFaces`). Its *jump* at a dart is `1` if the face on the left
belongs to `S` and the one on the right does not, `-1` in the opposite case, else `0`. The jump is a *flow* (`IsFlow`): at every node as much comes in as goes out.

* `Surface.mirror`: the same surface seen from the other side;
* `jump_isFlow`: the jump of a set of faces is a flow;
* `eq_of_jump_eq`: a set of faces is determined by its jump, unless the jump is `0`.
-/

namespace Malfatti

namespace Cores

namespace Surface

section Jump

variable {ι : Type*} {S T : Set (ι × ι)}

/-! ### Jumps -/

open Classical in
/-- `1` if the dart belongs to `S`, else `0`. -/
noncomputable def ind (S : Set (ι × ι)) (x y : ι) : ℤ := if (x, y) ∈ S then 1 else 0

lemma ind_mem {x y : ι} (h : (x, y) ∈ S) : ind S x y = 1 := by simp [ind, h]

lemma ind_notMem {x y : ι} (h : (x, y) ∉ S) : ind S x y = 0 := by simp [ind, h]

/-- The change from right to left at a dart. -/
noncomputable def jump (S : Set (ι × ι)) (x y : ι) : ℤ := ind S x y - ind S y x

lemma jump_swap (S : Set (ι × ι)) (x y : ι) : jump S y x = -jump S x y := by simp [jump]

lemma jump_eq_one {x y : ι} : jump S x y = 1 ↔ (x, y) ∈ S ∧ (y, x) ∉ S := by
  by_cases h1 : (x, y) ∈ S <;> by_cases h2 : (y, x) ∈ S <;> simp [jump, ind, h1, h2]

lemma jump_eq_neg_one {x y : ι} : jump S x y = -1 ↔ (y, x) ∈ S ∧ (x, y) ∉ S := by
  by_cases h1 : (x, y) ∈ S <;> by_cases h2 : (y, x) ∈ S <;> simp [jump, ind, h1, h2]

lemma jump_eq_zero {x y : ι} : jump S x y = 0 ↔ ((x, y) ∈ S ↔ (y, x) ∈ S) := by
  by_cases h1 : (x, y) ∈ S <;> by_cases h2 : (y, x) ∈ S <;> simp [jump, ind, h1, h2]

lemma jump_cases (S : Set (ι × ι)) (x y : ι) : jump S x y = 0 ∨ jump S x y = 1 ∨ jump S x y = -1 := by
  by_cases h1 : (x, y) ∈ S <;> by_cases h2 : (y, x) ∈ S <;> simp [jump, ind, h1, h2]

lemma jump_empty (x y : ι) : jump (∅ : Set (ι × ι)) x y = 0 := by simp [jump, ind]

lemma jump_diff (h : T ⊆ S) (x y : ι) : jump (S \ T) x y = jump S x y - jump T x y := by
  have key : ∀ x y, ind (S \ T) x y = ind S x y - ind T x y := by
    intro x y
    by_cases h1 : (x, y) ∈ T
    · simp [ind, h1, h h1]
    · by_cases h2 : (x, y) ∈ S <;> simp [ind, h1, h2]
  simp only [jump, key]; ring

end Jump

variable {ι : Type*} [Fintype ι] (G : Surface ι)

lemma adj_third' {u v : ι} (h : G.Adj u v) : G.Adj (G.third u v) u := by
  have := G.adj_third (G.adj_third h); rwa [G.third_third h] at this

lemma third_third' {u v : ι} (h : G.Adj u v) : G.third (G.third u v) u = v := by
  have := G.third_third (G.adj_third h); rwa [G.third_third h] at this

/-- The same surface seen from the other side. -/
def mirror : Surface ι where
  Adj := G.Adj
  third u v := G.third v u
  symm := G.symm
  ne := G.ne
  adj_third h := G.symm (G.adj_third' (G.symm h))
  third_third h := G.third_third' (G.symm h)
  conn S h1 h2 u v a b huv hS hab := by
    refine G.conn (fun x y => S y x) (fun {x y} hxy hs => ?_) (fun hxy hs => h2 (G.symm hxy) hs) (G.symm huv) hS (G.symm hab)
    have h3 := h1 (G.symm hxy) hs
    have h4 := h1 (G.symm (G.adj_third' hxy)) h3
    rwa [G.third_third' hxy] at h4
  exists_adj := G.exists_adj
  euler := G.euler

@[simp] lemma mirror_adj : G.mirror.Adj = G.Adj := rfl

@[simp] lemma mirror_third (u v : ι) : G.mirror.third u v = G.third v u := rfl

/-! ### Sets of faces -/

/-- `S` is a set of faces, as the set of the darts that have one of them on the left. -/
structure IsFaces (S : Set (ι × ι)) : Prop where
  adj : ∀ {u v}, (u, v) ∈ S → G.Adj u v
  next : ∀ {u v}, (u, v) ∈ S → (v, G.third u v) ∈ S

/-- All darts. -/
def darts : Set (ι × ι) := {p | G.Adj p.1 p.2}

variable {G} {S T : Set (ι × ι)}

@[simp] lemma mem_darts {u v : ι} : (u, v) ∈ G.darts ↔ G.Adj u v := Iff.rfl

namespace IsFaces

lemma prev (h : G.IsFaces S) {u v : ι} (hS : (u, v) ∈ S) : (G.third u v, u) ∈ S := by
  have := h.next (h.next hS); rwa [G.third_third (h.adj hS)] at this

lemma next_iff (h : G.IsFaces S) {u v : ι} (ha : G.Adj u v) : (v, G.third u v) ∈ S ↔ (u, v) ∈ S := by
  refine ⟨fun hS => ?_, h.next⟩
  have := h.next (h.next hS)
  rwa [G.third_third ha, G.third_third' ha] at this

lemma inter (hS : G.IsFaces S) (hT : G.IsFaces T) : G.IsFaces (S ∩ T) :=
  ⟨fun h => hS.adj h.1, fun h => ⟨hS.next h.1, hT.next h.2⟩⟩

lemma union (hS : G.IsFaces S) (hT : G.IsFaces T) : G.IsFaces (S ∪ T) :=
  ⟨fun h => h.elim hS.adj hT.adj, fun h => h.imp hS.next hT.next⟩

lemma diff (hS : G.IsFaces S) (hT : G.IsFaces T) : G.IsFaces (S \ T) :=
  ⟨fun h => hS.adj h.1, fun h => ⟨hS.next h.1, fun h' => h.2 ((hT.next_iff (hS.adj h.1)).1 h')⟩⟩

end IsFaces

lemma isFaces_darts : G.IsFaces G.darts := ⟨fun h => h, fun h => G.adj_third h⟩

lemma isFaces_empty : G.IsFaces ∅ := ⟨fun h => h.elim, fun h => h.elim⟩

/-- A set of faces that contains with each dart the reversed one is empty or everything. -/
lemma eq_empty_or_darts (hS : G.IsFaces S) (h : ∀ u v, (u, v) ∈ S → (v, u) ∈ S) : S = ∅ ∨ S = G.darts := by
  rcases S.eq_empty_or_nonempty with e | ⟨⟨u, v⟩, huv⟩
  · exact Or.inl e
  · refine Or.inr (Set.Subset.antisymm (fun p hp => hS.adj hp) ?_)
    rintro ⟨a, b⟩ hab
    exact G.conn (fun x y => (x, y) ∈ S) (fun _ h => hS.next h) (fun _ h' => h _ _ h') (hS.adj huv) huv hab

/-! ### Flows -/

lemma jump_darts (x y : ι) : jump G.darts x y = 0 := jump_eq_zero.2 ⟨fun h => G.symm h, fun h => G.symm h⟩

lemma jump_ne_zero (hS : G.IsFaces S) {x y : ι} (h : jump S x y ≠ 0) : G.Adj x y := by
  rcases jump_cases S x y with h0 | h1 | h1
  · exact absurd h0 h
  · exact hS.adj (jump_eq_one.1 h1).1
  · exact G.symm (hS.adj (jump_eq_neg_one.1 h1).1)

/-- Every node gets as much as it gives away. -/
structure IsFlow (c : ι → ι → ℤ) : Prop where
  swap : ∀ x y, c y x = -c x y
  sum : ∀ x, ∑ y, c x y = 0

lemma jump_isFlow (hS : G.IsFaces S) : IsFlow (jump S) := by
  classical
  refine ⟨jump_swap S, fun x => ?_⟩
  simp only [jump, Finset.sum_sub_distrib, sub_eq_zero, ind, Finset.sum_boole]
  congr 1
  refine Finset.card_bij' (fun y _ => G.third x y) (fun y _ => G.third y x) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hS.prev hy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hS.next hy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact G.third_third' (hS.adj hy)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact G.third_third (hS.adj hy)

lemma eq_or_eq_compl (hS : G.IsFaces S) (hT : G.IsFaces T) (h : ∀ x y, jump S x y = jump T x y) : S = T ∨ S = G.darts \ T := by
  have hU : G.IsFaces ((S ∩ T) ∪ (G.darts \ (S ∪ T))) := (hS.inter hT).union (isFaces_darts.diff (hS.union hT))
  have key : ∀ u v, G.Adj u v → ((u, v) ∈ (S ∩ T) ∪ (G.darts \ (S ∪ T)) ↔ ((u, v) ∈ S ↔ (u, v) ∈ T)) := by
    intro u v ha
    by_cases h1 : (u, v) ∈ S <;> by_cases h2 : (u, v) ∈ T <;> simp [h1, h2, ha]
  have hsw : ∀ u v, (u, v) ∈ (S ∩ T) ∪ (G.darts \ (S ∪ T)) → (v, u) ∈ (S ∩ T) ∪ (G.darts \ (S ∪ T)) := by
    intro u v huv
    have ha := hU.adj huv
    have h1 := (key u v ha).1 huv
    refine (key v u (G.symm ha)).2 ?_
    have h2 := h u v
    by_cases a1 : (u, v) ∈ S <;> by_cases a2 : (v, u) ∈ S <;> by_cases a3 : (v, u) ∈ T <;> simp_all [jump, ind]
  rcases eq_empty_or_darts hU hsw with e | e
  · refine Or.inr (Set.ext fun ⟨u, v⟩ => ⟨fun hs => ⟨hS.adj hs, fun ht => ?_⟩, fun ⟨ha, ht⟩ => ?_⟩)
    · have := (key u v (hS.adj hs)).2 ⟨fun _ => ht, fun _ => hs⟩
      rw [e] at this; exact this
    · by_contra hs
      have := (key u v ha).2 ⟨fun h => absurd h hs, fun h => absurd h ht⟩
      rw [e] at this; exact this
  · refine Or.inl (Set.ext fun ⟨u, v⟩ => ?_)
    by_cases ha : G.Adj u v
    · exact (key u v ha).1 (by rw [e]; exact ha)
    · exact ⟨fun h => absurd (hS.adj h) ha, fun h => absurd (hT.adj h) ha⟩

/-- A set of faces with a boundary is determined by it. -/
lemma eq_of_jump_eq (hS : G.IsFaces S) (hT : G.IsFaces T) (h : ∀ x y, jump S x y = jump T x y) {a b : ι} (hab : jump S a b ≠ 0) :
    S = T := by
  rcases eq_or_eq_compl hS hT h with e | e
  · exact e
  · refine absurd ?_ hab
    have h1 := h a b
    rw [e, jump_diff (show T ⊆ G.darts from fun p hp => hT.adj hp), jump_darts] at h1
    rw [h a b]; omega

lemma jump_eq_zero_imp (hS : G.IsFaces S) (h : ∀ x y, jump S x y = 0) : S = ∅ ∨ S = G.darts :=
  eq_empty_or_darts hS fun u v huv => (jump_eq_zero.1 (h u v)).1 huv

/-- All darts at `z` are in `S`: the node lies inside. -/
def Inner (G : Surface ι) (S : Set (ι × ι)) (z : ι) : Prop := ∀ y, G.Adj z y → (z, y) ∈ S ∧ (y, z) ∈ S

lemma Inner.mono (hST : S ⊆ T) {z : ι} (h : G.Inner S z) : G.Inner T z := fun y hy => ⟨hST (h y hy).1, hST (h y hy).2⟩

end Surface

end Cores

end Malfatti
