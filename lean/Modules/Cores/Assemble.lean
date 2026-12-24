import Modules.Cores.Defs
import Checker.Check
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# From discs that pass the checks to `LosesIn`

`losesIn_of_contacts`: discs `E i` for the core and for its faces that satisfy all contacts, and an inequality for their areas. The trees of `Check` become the trees `Fill` of the statement. With `N = k` discs nothing is put into
the faces, and discs that are large enough reach everything (`exists_big`).
-/

namespace Malfatti

namespace Cores

open Filter

namespace Check

/-- The disc at a node `a ≥ 3`, or the outer node `a < 3`, is reached by the disc `D`. -/
def Hit (v : Fin 3 → LVec) (E : ℕ → Disc) (a : ℕ) (D : Disc) : Prop := if h : a < 3 then Reaches (v ⟨a, h⟩) D else Overlap (E (a - 3)) D

/-- The tree with its discs. -/
def Tree.toFill (E : ℕ → Disc) : Tree → Fill
  | leaf i => .leaf (E i)
  | node i a b c => .node (E i) (a.toFill E) (b.toFill E) (c.toFill E)

variable {v : Fin 3 → LVec} {E : ℕ → Disc}

lemma Tree.valid (hr : ∀ i, 0 ≤ (E i).r) : ∀ (t : Tree) (p q s : ℕ), (∀ e ∈ t.contacts p q s, Hit v E e.1 (E e.2)) → (t.toFill E).Valid (Hit v E p) (Hit v E q) (Hit v E s)
  | leaf i, p, q, s, h => ⟨hr i, h (p, i) (by simp [contacts]), h (q, i) (by simp [contacts]), h (s, i) (by simp [contacts])⟩
  | node i a b c, p, q, s, h => by
    have e : Hit v E (i + 3) = Overlap (E i) := by funext D; simp [Hit]
    refine ⟨⟨hr i, h (p, i) (by simp [contacts]), h (q, i) (by simp [contacts]), h (s, i) (by simp [contacts])⟩, ?_, ?_, ?_⟩
    · rw [← e]; exact a.valid hr p q (i + 3) fun x hx => h x (by simp [contacts, hx])
    · rw [← e]; exact b.valid hr q s (i + 3) fun x hx => h x (by simp [contacts, hx])
    · rw [← e]; exact c.valid hr s p (i + 3) fun x hx => h x (by simp [contacts, hx])

lemma Tree.leafLe {τ : ℝ} : ∀ t : Tree, (∀ i ∈ t.leaves, (E i).r ^ 2 ≤ τ) → (t.toFill E).LeafLe τ
  | leaf i, h => h i (by simp [leaves])
  | node _ a b c, h => ⟨a.leafLe fun i hi => h i (by simp [leaves, hi]), b.leafLe fun i hi => h i (by simp [leaves, hi]), c.leafLe fun i hi => h i (by simp [leaves, hi])⟩

lemma Tree.extra {τ : ℝ} : ∀ t : Tree, (t.toFill E).extra τ = (t.inner.map fun i => max 0 ((E i).r ^ 2 - τ)).sum
  | leaf _ => by simp [inner, toFill, Fill.extra]
  | node _ a b c => by simp [inner, toFill, Fill.extra, a.extra, b.extra, c.extra]; ring

/-- Large discs reach everything. -/
lemma exists_big (hv : ∀ i, 0 ≤ v i 2) (l : List ℕ) : ∃ D : Disc, 0 ≤ D.r ∧ ∀ a ∈ l, Hit v E a D := by
  have h1 : ∀ a, ∀ᶠ r : ℝ in atTop, Hit v E a ⟨0, 0, r⟩ := fun a => by
    by_cases h : a < 3
    · filter_upwards [eventually_ge_atTop (max 0 (v ⟨a, h⟩ 3 / 2))] with r hr
      have h2 := (le_max_left _ _).trans hr
      have h3 := (le_max_right _ _).trans hr
      simp only [Hit, h, dite_eq_left, Reaches]
      nlinarith [mul_nonneg (hv ⟨a, h⟩) (sq_nonneg r)]
    · filter_upwards [eventually_ge_atTop (max 0 (|(E (a - 3)).x| + |(E (a - 3)).y| - (E (a - 3)).r))] with r hr
      have h3 := (le_max_right _ _).trans hr
      simp only [Hit, h, dite_eq_right, not_false_eq_true, Overlap]
      have h4 := abs_nonneg (E (a - 3)).x
      have h5 := abs_nonneg (E (a - 3)).y
      have h6 : ((E (a - 3)).x - 0) ^ 2 + ((E (a - 3)).y - 0) ^ 2 ≤ (|(E (a - 3)).x| + |(E (a - 3)).y|) ^ 2 := by
        rw [sub_zero, sub_zero, ← sq_abs (E (a - 3)).x, ← sq_abs (E (a - 3)).y]; nlinarith
      exact h6.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have h2 : ∀ᶠ r : ℝ in atTop, ∀ a ∈ l, Hit v E a ⟨0, 0, r⟩ := by
    induction l with
    | nil => simp
    | cons a l ih => filter_upwards [h1 a, ih] with r h h'; simpa using ⟨h, h'⟩
  obtain ⟨r, h3, h4⟩ := (h2.and (eventually_ge_atTop 0)).exists
  exact ⟨⟨0, 0, r⟩, h4, h3⟩

lemma distinct_nodup : ∀ (l : List ℕ) (seen : ℕ), distinct seen l = true → l.Nodup ∧ ∀ x ∈ l, seen.testBit x = false
  | [], _, _ => by simp
  | x :: l, seen, h => by
    simp only [distinct, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := distinct_nodup l _ h2
    have h5 : ∀ y ∈ l, seen.testBit y = false ∧ y ≠ x := fun y hy => by
      have := h4 y hy
      rw [show Nat.lor seen (2 ^ x) = seen ||| 2 ^ x from rfl, Nat.testBit_or, Bool.or_eq_false_iff] at this
      refine ⟨this.1, fun h => ?_⟩
      rw [h, Nat.testBit_two_pow_self] at this
      exact absurd this.2 (by simp)
    refine ⟨List.nodup_cons.2 ⟨fun hx => (h5 x hx).2 rfl, h3⟩, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · have h6 := Nat.eq_of_beq_eq_true h1
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : Nat.shiftRight seen y = seen / 2 ^ y := Nat.shiftRight_eq_div_pow seen y
      rw [this] at h6
      simp [h6]
    · exact (h5 y hy).1

/-- What `fits` says. -/
structure Fits (n : ℕ) (L : Leaf) (F : List Tree) (m : ℕ) : Prop where
  edge : ∀ e ∈ L.edges, 3 ≤ e.1 ∨ 3 ≤ e.2
  lt : ∀ e ∈ contacts L F, e.2 < m
  le : L.k ≤ m
  trees : n = L.k ∨ (F.length = L.faces.length ∧ L.faces.Nodup)

lemma fits_sound {n : ℕ} {L : Leaf} {F : List Tree} {m : ℕ} (h : fits n L F m = true) : Fits n L F m := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun e he => ?_, fun e he => ?_, Nat.le_of_ble_eq_true h3, ?_⟩
  · exact (h1 e he).imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true
  · exact Nat.le_of_ble_eq_true (h2 e he)
  · exact h4.imp Nat.eq_of_beq_eq_true fun h => ⟨Nat.eq_of_beq_eq_true h.1, (distinct_nodup _ _ h.2).1.of_map _⟩

/-- **Contacts and areas give `LosesIn`.** `E i` is the disc `i`, `N ≤ n` the number of discs. -/
theorem losesIn_of_contacts {n m N : ℕ} {L : Leaf} {F : List Tree} {R : List ℝ → Prop} (hF : Fits n L F m) (hv : ∀ i, 0 ≤ v i 2) (hr : ∀ i, 0 ≤ (E i).r)
    (hc : ∀ e ∈ contacts L F, Hit v E e.1 (E e.2)) (hkN : L.k ≤ N) (hNn : N ≤ n) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : N ≠ L.k → ∀ i ∈ F.flatMap Tree.leaves, (E i).r ^ 2 ≤ τ)
    {g : List ℝ} (hg : R g) (hgN : g.length = N)
    (hsum : ((List.range L.k).map fun i => (E i).r ^ 2).sum + (if N = L.k then 0 else (N - L.k : ℕ) * τ + ((F.flatMap Tree.inner).map fun i => max 0 ((E i).r ^ 2 - τ)).sum)
      < (g.map (· ^ 2)).sum) : LosesIn v R L N := by
  set E' : ℕ → Disc := fun a => E (a - 3) with hE'
  have hreach : ∀ a, (fun D => if h : a < 3 then Reaches (v ⟨a, h⟩) D else Overlap (E' a) D) = Hit v E a := fun a => rfl
  have hedges : ∀ e ∈ L.edges, (3 ≤ e.2 → Hit v E e.1 (E' e.2)) ∧ (e.2 < 3 → Hit v E e.2 (E' e.1)) := fun e he => by
    have h : (bif Nat.ble 3 e.2 then (e.1, e.2 - 3) else (e.2, e.1 - 3)) ∈ contacts L F := List.mem_append_left _ (List.mem_map_of_mem he)
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · rw [Nat.ble_eq_true_of_le h3] at h; exact hc _ h
    · have : Nat.ble 3 e.2 = false := Bool.eq_false_iff.2 fun h => absurd (Nat.le_of_ble_eq_true h) (by omega)
      rw [this] at h; exact hc _ h
  by_cases hN : N = L.k
  · -- nothing in the faces
    obtain ⟨D, hD, hD'⟩ := exists_big (v := v) (E := E) hv (L.faces.flatMap fun t => [t.1, t.2.1, t.2.2])
    refine ⟨E', fun _ => .leaf D, D.r ^ 2, g, fun a _ _ => hr _, hedges, fun t ht => ⟨⟨hD, ?_, ?_, ?_⟩, le_rfl⟩, sq_nonneg _, hg, hgN, ?_⟩
    · exact hD' _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)
    · exact hD' _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)
    · exact hD' _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)
    · rw [ite_eq_left hN] at hsum
      simp only [Fill.extra, List.map_const', List.sum_replicate, hN, Nat.sub_self, Nat.cast_zero, zero_mul, smul_zero, hE', Nat.add_sub_cancel]
      simpa using hsum
  · have hn : n ≠ L.k := fun h => hN (by omega)
    obtain ⟨hlen, hnd⟩ := hF.trees.resolve_left hn
    rw [ite_eq_right hN] at hsum
    -- the tree of a face
    set T : ℕ × ℕ × ℕ → Tree := fun t => F.getD (L.faces.idxOf t) default with hT
    have hTi : ∀ i (h : i < L.faces.length), T L.faces[i] = F[i]'(hlen ▸ h) := fun i h => by
      simp only [hT]
      rw [hnd.idxOf_getElem i h, List.getD_eq_getElem]
    have hmap : L.faces.map T = F := by
      refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
      rw [List.getElem_map, hTi]
    have hmem : ∀ t ∈ L.faces, T t ∈ F ∧ ∀ x ∈ (T t).contacts t.1 t.2.1 t.2.2, x ∈ contacts L F := fun t ht => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      rw [hTi i hi]
      refine ⟨List.getElem_mem _, fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨(L.faces[i], F[i]'(hlen ▸ hi)), ?_, hx⟩)⟩
      have : (L.faces.zip F)[i]'(by simp; omega) = (L.faces[i], F[i]'(hlen ▸ hi)) := List.getElem_zip
      rw [← this]; exact List.getElem_mem _
    refine ⟨E', fun t => (T t).toFill E, τ, g, fun a _ _ => hr _, hedges, fun t ht => ⟨?_, ?_⟩, hτ0, hg, hgN, ?_⟩
    · exact (T t).valid hr _ _ _ fun x hx => hc x ((hmem t ht).2 x hx)
    · exact (T t).leafLe fun i hi => hτ hN i (List.mem_flatMap.2 ⟨T t, (hmem t ht).1, hi⟩)
    · have h1 : (L.faces.map fun t => ((T t).toFill E).extra τ).sum = ((F.flatMap Tree.inner).map fun i => max 0 ((E i).r ^ 2 - τ)).sum := by
        have : (L.faces.map fun t => ((T t).toFill E).extra τ) = F.map fun t => (t.toFill E).extra τ := by
          conv_rhs => rw [← hmap, List.map_map]
          rfl
        rw [this]
        clear * -
        induction F with
        | nil => simp
        | cons t F ih => rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih, Tree.extra]
      simp only [h1, hE', Nat.add_sub_cancel]
      linarith

end Check

end Cores

end Malfatti
