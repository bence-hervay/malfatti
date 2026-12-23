import Modules.General.Enumerate
import Modules.General.Model

/-!
# Listing the triangulations

`search n leaf` runs through all triangulations of the outer triangle with `n` inner nodes, and evaluates `leaf` on
each. Nodes are numbers: `0, 1, 2` are the sides, `3, 4, …` the discs in the order in which they are found. A state
consists of the darts `u → v` with known third node `w` of the face on their left (`th`), and the darts whose face is
still unknown (`todo`). One step takes the first open dart and tries all known nodes and one new disc.

`search_sound`: if the search succeeds, every `Model` is, up to the names of the discs, one of the leaves on which
`leaf` was evaluated. No planarity is needed in the proof, because the model satisfies Euler's bound (`card_le`) and is
connected.

The number of leaves is `1, 3, 13, 68, 399, 2530, …`, <https://oeis.org/A000260>.
-/

namespace Malfatti

namespace Search

lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

lemma blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

lemma find_eq_succ {th : Faces} {u v w : ℕ} (h : find th u v = w + 1) : (u, v, w) ∈ th := by
  induction th with
  | nil => simp [find] at h
  | cons t th ih =>
    obtain ⟨a, b, c⟩ := t
    simp only [find] at h
    by_cases hc : (Nat.beq a u && Nat.beq b v) = true
    · rw [hc, Bool.cond_true] at h
      simp only [Bool.and_eq_true, beq_iff] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain rfl : c = w := by omega
      exact List.mem_cons_self
    · rw [Bool.not_eq_true] at hc
      rw [hc, Bool.cond_false] at h
      exact List.mem_cons_of_mem _ (ih h)

lemma find_eq_zero {th : Faces} {u v : ℕ} (h : find th u v = 0) (w : ℕ) : (u, v, w) ∉ th := by
  induction th with
  | nil => simp
  | cons t th ih =>
    obtain ⟨a, b, c⟩ := t
    simp only [find] at h
    by_cases hc : (Nat.beq a u && Nat.beq b v) = true
    · rw [hc, Bool.cond_true] at h; omega
    · rw [Bool.not_eq_true] at hc
      rw [hc, Bool.cond_false] at h
      intro hm
      rcases List.mem_cons.1 hm with e | hm
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        simp at hc
      · exact ih h hm

lemma isOut_iff {u v : ℕ} : isOut u v = true ↔ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 2) := by
  simp only [isOut, Bool.or_eq_true, Bool.and_eq_true, beq_iff, or_assoc]

lemma free_iff {th : Faces} {u v : ℕ} : free th u v = true ↔ isOut u v = false ∧ find th u v = 0 := by
  simp only [free, Bool.and_eq_true, Bool.not_eq_true', beq_iff]

end Search

open Search

variable {n : ℕ} {φ : Fin 3 → ℝ} {r : Fin n → ℝ}

/-- Every contact has a face on its left, except the outer sides of the contacts between sides. -/
lemma Model.exists_face (M : Model n φ r) {u v : Node n} (h : M.Adj u v)
    (hout : ∀ s, ¬ (u = .inl (s + 1) ∧ v = .inl s)) : ∃ w, M.Face u v w := by
  rcases u with s | i
  · rcases v with s' | j
    · rcases Triangle.fin3_ne_cases (fun e => M.ne h (by rw [e]) : s ≠ s') with rfl | rfl
      · exact M.side s
      · exact absurd ⟨rfl, rfl⟩ (hout s')
    · obtain ⟨w, hw⟩ := M.prev (M.symm h)
      exact ⟨w, M.cyc (M.cyc hw)⟩
  · exact M.next h

/-- The state `(k, th, todo)` of the search describes a part of the model `M`, with names `f` for the nodes. -/
structure Search.State (M : Model n φ r) (f : ℕ → Node n) (k : ℕ) (th : Faces) (todo : List (ℕ × ℕ)) : Prop where
  side : ∀ s : Fin 3, f s = .inl s
  disc : ∀ i < k, ∃ j, f (i + 3) = .inr j
  inj : ∀ a < k + 3, ∀ b < k + 3, f a = f b → a = b
  lt : ∀ {u v w}, (u, v, w) ∈ th → u < k + 3
  face : ∀ {u v w}, (u, v, w) ∈ th → M.Face (f u) (f v) (f w)
  cyc : ∀ {u v w}, (u, v, w) ∈ th → (v, w, u) ∈ th
  closed : ∀ {u v w}, (u, v, w) ∈ th → isOut v u = true ∨ (∃ x, (v, u, x) ∈ th) ∨ (v, u) ∈ todo
  start : ∀ s : Fin 3, (∃ x, ((s : ℕ), ((s + 1 : Fin 3) : ℕ), x) ∈ th) ∨ ((s : ℕ), ((s + 1 : Fin 3) : ℕ)) ∈ todo
  tlt : ∀ {u v}, (u, v) ∈ todo → u < k + 3 ∧ v < k + 3
  tadj : ∀ {u v}, (u, v) ∈ todo → M.Adj (f u) (f v)
  tfree : ∀ {u v}, (u, v) ∈ todo → free th u v = true
  trev : ∀ {u v}, (u, v) ∈ todo → isOut v u = true ∨ ∃ x, (v, u, x) ∈ th
  nodup : (th.map (fun t => (t.1, t.2.1)) ++ todo).Nodup

namespace Search.State

variable {M : Model n φ r} {f : ℕ → Node n} {k : ℕ} {th : Faces} {todo : List (ℕ × ℕ)}

lemma lt' (S : State M f k th todo) {u v w : ℕ} (h : (u, v, w) ∈ th) : u < k + 3 ∧ v < k + 3 ∧ w < k + 3 :=
  ⟨S.lt h, S.lt (S.cyc h), S.lt (S.cyc (S.cyc h))⟩

/-- Small names are the sides. -/
lemma side' (S : State M f k th todo) {a : ℕ} (h : a < 3) : f a = .inl ⟨a, h⟩ := S.side ⟨a, h⟩

lemma name (S : State M f k th todo) {a : ℕ} (h : a < k + 3) :
    (∃ s : Fin 3, a = s ∧ f a = .inl s) ∨ (3 ≤ a ∧ ∃ j, f a = .inr j) := by
  by_cases h3 : a < 3
  · exact Or.inl ⟨⟨a, h3⟩, rfl, S.side' h3⟩
  · obtain ⟨j, hj⟩ := S.disc (a - 3) (by omega)
    rw [show a - 3 + 3 = a by omega] at hj
    exact Or.inr ⟨by omega, j, hj⟩

lemma name_side (S : State M f k th todo) {a : ℕ} (h : a < k + 3) {s : Fin 3} (e : f a = .inl s) : a = s := by
  rcases S.name h with ⟨s', e1, e2⟩ | ⟨-, j, e2⟩
  · rw [e2] at e; rw [e1, Sum.inl_injective e]
  · rw [e2] at e; exact absurd e (by simp)

/-- `isOut` recognises the outer darts. -/
lemma out_iff (S : State M f k th todo) {u v : ℕ} (hu : u < k + 3) (hv : v < k + 3) :
    isOut u v = true ↔ ∃ s, f u = .inl (s + 1) ∧ f v = .inl s := by
  rw [isOut_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, S.side 1, S.side 0⟩
    · exact ⟨1, S.side 2, S.side 1⟩
    · exact ⟨2, S.side 0, S.side 2⟩
  · rintro ⟨s, h1, h2⟩
    rw [S.name_side hu h1, S.name_side hv h2]
    have : ∀ s : Fin 3, ((s + 1 : Fin 3) : ℕ) = 1 ∧ (s : ℕ) = 0 ∨ ((s + 1 : Fin 3) : ℕ) = 2 ∧ (s : ℕ) = 1 ∨
        ((s + 1 : Fin 3) : ℕ) = 0 ∧ (s : ℕ) = 2 := by decide
    exact this s

lemma k_le (S : State M f k th todo) : k ≤ n := by
  have h : ∀ i : Fin k, ∃ j, f (i + 3) = .inr j := fun i => S.disc i i.2
  choose g hg using h
  have hinj : Function.Injective g := fun a b e => by
    have := S.inj (a + 3) (by omega) (b + 3) (by omega) (by rw [hg, hg, e])
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective g hinj

/-- A dart with known face: the third node is determined. -/
lemma third_eq (S : State M f k th todo) {u v w x : ℕ} (h : (u, v, w) ∈ th) (hx : x < k + 3)
    (hF : M.Face (f u) (f v) (f x)) : x = w :=
  S.inj x hx w (S.lt' h).2.2 (M.unique hF (S.face h))

/-- **Euler's bound for the state.** -/
lemma length_le (S : State M f k th todo) : th.length + todo.length ≤ 6 * n + 3 := by
  classical
  let L : List (ℕ × ℕ) := (1, 0) :: (2, 1) :: (0, 2) :: (th.map (fun t => (t.1, t.2.1)) ++ todo)
  have hout : ∀ d ∈ th.map (fun t => (t.1, t.2.1)) ++ todo, isOut d.1 d.2 = false := by
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨⟨u, v, w⟩, ht, rfl⟩ := List.mem_map.1 hd
      by_contra hc
      rw [Bool.not_eq_false] at hc
      obtain ⟨s, h1, h2⟩ := (S.out_iff (S.lt ht) (S.lt' ht).2.1).1 hc
      have := S.face ht
      rw [h1, h2] at this
      exact M.outer s _ this
    · exact (free_iff.1 (S.tfree hd)).1
  have hnod : L.Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, S.nodup⟩⟩⟩
    · intro h
      rcases List.mem_cons.1 h with h | h
      · simp at h
      rcases List.mem_cons.1 h with h | h
      · simp at h
      exact absurd (hout _ h) (by decide)
    · intro h
      rcases List.mem_cons.1 h with h | h
      · simp at h
      exact absurd (hout _ h) (by decide)
    · intro h; exact absurd (hout _ h) (by decide)
  have hprop : ∀ d ∈ L, d.1 < k + 3 ∧ d.2 < k + 3 ∧ M.Adj (f d.1) (f d.2) := by
    have hs : ∀ s : Fin 3, M.Adj (.inl (s + 1)) (.inl s) := fun s => by
      obtain ⟨w, hw⟩ := M.side s; exact M.symm (M.adj hw)
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · refine ⟨by simp only; omega, by simp only; omega, ?_⟩
      have h1 := S.side 1; have h0 := S.side 0; exact (h1 ▸ h0 ▸ hs 0 : M.Adj (f 1) (f 0))
    rcases List.mem_cons.1 hd with rfl | hd
    · refine ⟨by simp only; omega, by simp only; omega, ?_⟩
      have h1 := S.side 2; have h0 := S.side 1; exact (h1 ▸ h0 ▸ hs 1 : M.Adj (f 2) (f 1))
    rcases List.mem_cons.1 hd with rfl | hd
    · refine ⟨by simp only; omega, by simp only; omega, ?_⟩
      have h1 := S.side 0; have h0 := S.side 2; exact (h1 ▸ h0 ▸ hs 2 : M.Adj (f 0) (f 2))
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨⟨u, v, w⟩, ht, rfl⟩ := List.mem_map.1 hd
      exact ⟨S.lt ht, (S.lt' ht).2.1, M.adj (S.face ht)⟩
    · exact ⟨(S.tlt hd).1, (S.tlt hd).2, S.tadj hd⟩
  have hcard := M.card_le (L.toFinset.image fun d => (f d.1, f d.2)) (by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hp
    exact (hprop d (List.mem_toFinset.1 hd)).2.2)
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnod] at hcard
  · simp only [L, List.length_cons, List.length_append, List.length_map] at hcard; omega
  · intro d hd d' hd' e
    have h1 := hprop d (List.mem_toFinset.1 hd)
    have h2 := hprop d' (List.mem_toFinset.1 hd')
    exact Prod.ext (S.inj _ h1.1 _ h2.1 (congrArg Prod.fst e)) (S.inj _ h1.2.1 _ h2.2.1 (congrArg Prod.snd e))

/-- **No open darts**: every disc of the model has a name, and a dart with known face points to it. -/
lemma reached (S : State M f k th []) (i : Fin n) : ∃ a b c, (a, b, c) ∈ th ∧ f b = .inr i := by
  have key := M.connected (fun u v => ∃ a b c, (a, b, c) ∈ th ∧ f a = u ∧ f b = v)
    (by rintro u v ⟨a, b, c, h, rfl, rfl⟩; exact M.adj (S.face h))
    (fun s => by
      rcases S.start s with ⟨x, hx⟩ | h
      · exact ⟨_, _, x, hx, S.side s, S.side (s + 1)⟩
      · simp at h)
    (by
      rintro u v w ⟨a, b, c, h, rfl, rfl⟩ hF
      rw [M.unique hF (S.face h)]
      exact ⟨⟨_, _, _, S.cyc h, rfl, rfl⟩, ⟨_, _, _, S.cyc (S.cyc h), rfl, rfl⟩⟩)
    (by
      rintro u v ⟨a, b, c, h, rfl, rfl⟩ hs
      rcases S.closed h with h' | ⟨x, hx⟩ | h'
      · obtain ⟨s, h1, h2⟩ := (S.out_iff (S.lt' h).2.1 (S.lt h)).1 h'
        exact absurd ⟨h2, h1⟩ (hs s)
      · exact ⟨_, _, x, hx, rfl, rfl⟩
      · simp at h')
  obtain ⟨-, a, b, c, h, -, hb⟩ := key i
  exact ⟨a, b, c, h, hb⟩

/-- No open darts: all discs have been found. -/
lemma complete (S : State M f k th []) : k = n := by
  refine le_antisymm S.k_le ?_
  have hsurj : ∀ i : Fin n, ∃ a : Fin k, f (a + 3) = .inr i := by
    intro i
    obtain ⟨a, b, c, h, hb⟩ := S.reached i
    have hlt := (S.lt' h).2.1
    rcases S.name hlt with ⟨s, -, e⟩ | ⟨h3, -⟩
    · rw [e] at hb; exact absurd hb (by simp)
    · exact ⟨⟨b - 3, by omega⟩, by simp only; rwa [show b - 3 + 3 = b by omega]⟩
  choose g hg using hsurj
  have hinj : Function.Injective g := fun a b e => Sum.inr_injective (by rw [← hg, ← hg, e])
  simpa using Fintype.card_le_of_injective g hinj

/-- **One step**: the face on the left of the first open dart is known or has a new disc as third node. -/
lemma step {u v : ℕ} (S : State M f k th ((u, v) :: todo)) :
    ∃ w < min (k + 4) (n + 3), w ≠ u ∧ w ≠ v ∧ free th v w = true ∧ free th w u = true ∧
      ∃ f', State M f' (bif Nat.beq w (k + 3) then k + 1 else k) (addFace th u v w) (addTodo th u v w todo) := by
  have hmem : (u, v) ∈ (u, v) :: todo := List.mem_cons_self
  obtain ⟨hu, hv⟩ := S.tlt hmem
  obtain ⟨hout, hfind⟩ := free_iff.1 (S.tfree hmem)
  obtain ⟨W, hW⟩ := M.exists_face (S.tadj hmem) fun s hs => by
    have := (S.out_iff hu hv).2 ⟨s, hs⟩
    rw [hout] at this; exact absurd this (by simp)
  -- names with `W` added
  obtain ⟨w, f', k', hw, hk', hk1, hk2, hW', hold, hdisc, hinj⟩ : ∃ (w : ℕ) (f' : ℕ → Node n) (k' : ℕ),
      w < min (k + 4) (n + 3) ∧ k' = (bif Nat.beq w (k + 3) then k + 1 else k) ∧ k ≤ k' ∧ w < k' + 3 ∧ f' w = W ∧
      (∀ a < k + 3, f' a = f a) ∧ (∀ i < k', ∃ j, f' (i + 3) = .inr j) ∧
      (∀ a < k' + 3, ∀ b < k' + 3, f' a = f' b → a = b) := by
    have hkn := S.k_le
    by_cases hex : ∃ w < k + 3, f w = W
    · obtain ⟨w, hw, e⟩ := hex
      have : Nat.beq w (k + 3) = false := by
        rw [Bool.eq_false_iff]; intro h; have := Nat.eq_of_beq_eq_true h; omega
      exact ⟨w, f, k, by omega, by rw [this]; rfl, le_rfl, hw, e, fun _ _ => rfl, S.disc, S.inj⟩
    · push Not at hex
      have hWd : ∃ j, W = .inr j := by
        rcases W with s | j
        · exact absurd (S.side s) (hex s (by omega))
        · exact ⟨j, rfl⟩
      obtain ⟨j, rfl⟩ := hWd
      have hlt : k < n := by
        refine lt_of_le_of_ne hkn fun e => ?_
        subst e
        have h : ∀ i : Fin k, ∃ j, f (i + 3) = .inr j := fun i => S.disc i i.2
        choose g hg using h
        have hinj : Function.Injective g := fun a b e => by
          have := S.inj (a + 3) (by omega) (b + 3) (by omega) (by rw [hg, hg, e])
          exact Fin.ext (by omega)
        obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hinj) j
        exact hex (i + 3) (by omega) (by rw [hg, hi])
      refine ⟨k + 3, fun a => if a = k + 3 then .inr j else f a, k + 1, by omega, by simp, by omega, by omega,
        by simp, fun a ha => by simp only [ite_eq_right (show a ≠ k + 3 by omega)], fun i hi => ?_, fun a ha b hb e => ?_⟩
      · by_cases hik : i = k
        · exact ⟨j, by simp [hik]⟩
        · obtain ⟨j', hj'⟩ := S.disc i (by omega)
          exact ⟨j', by simp [hik, hj']⟩
      · by_cases h1 : a = k + 3 <;> by_cases h2 : b = k + 3
        · rw [h1, h2]
        · simp only [h1, h2, ite_true, ite_false] at e
          exact absurd e.symm (hex b (by omega))
        · simp only [h1, h2, ite_true, ite_false] at e
          exact absurd e (hex a (by omega))
        · simp only [h1, h2, ite_false] at e
          exact S.inj a (by omega) b (by omega) e
  have eu := hold u hu
  have ev := hold v hv
  have hside : ∀ s : Fin 3, f' s = .inl s := fun s => by rw [hold s (by omega), S.side s]
  have hF : M.Face (f' u) (f' v) (f' w) := by rw [eu, ev, hW']; exact hW
  have hF2 := M.cyc hF
  have hF3 := M.cyc hF2
  have a1 := M.adj hF
  have a2 := M.adj hF2
  have a3 := M.adj hF3
  have huw : w ≠ u := fun e => M.ne a3 (by rw [e])
  have hvw : w ≠ v := fun e => M.ne a2 (by rw [e])
  have huv : u ≠ v := fun e => M.ne a1 (by rw [e])
  have hface : ∀ {a b c}, (a, b, c) ∈ th → M.Face (f' a) (f' b) (f' c) := fun h => by
    obtain ⟨h1, h2, h3⟩ := S.lt' h
    rw [hold _ h1, hold _ h2, hold _ h3]; exact S.face h
  have hu' : u < k' + 3 := by omega
  have hv' : v < k' + 3 := by omega
  -- `isOut` under the new names
  have hout' : ∀ {a b}, a < k' + 3 → b < k' + 3 → M.Adj (f' a) (f' b) → ∀ c, M.Face (f' a) (f' b) c →
      isOut a b = false := by
    intro a b ha hb _ c hc
    by_contra h
    rw [Bool.not_eq_false, isOut_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact M.outer 0 c ((hside 1 : f' 1 = .inl 1) ▸ (hside 0 : f' 0 = .inl 0) ▸ hc)
    · exact M.outer 1 c ((hside 2 : f' 2 = .inl 2) ▸ (hside 1 : f' 1 = .inl 1) ▸ hc)
    · exact M.outer 2 c ((hside 0 : f' 0 = .inl 0) ▸ (hside 2 : f' 2 = .inl 2) ▸ hc)
  have nofind : ∀ {a b}, (∀ c, (a, b, c) ∉ th) → find th a b = 0 := fun h => by
    rcases e : find th _ _ with _ | c
    · rfl
    · exact absurd (find_eq_succ e) (h c)
  -- the two other darts of the face have no known face, otherwise `u → v` had one
  have hf1 : ∀ c, (v, w, c) ∉ th := fun c h => by
    have hc := (S.lt' h).2.2
    have : c = u := hinj c (by omega) u hu' (M.unique (hface h) hF2)
    subst this
    exact find_eq_zero hfind _ (S.cyc (S.cyc h))
  have hf2 : ∀ c, (w, u, c) ∉ th := fun c h => by
    have hc := (S.lt' h).2.2
    have : c = v := hinj c (by omega) v hv' (M.unique (hface h) hF3)
    subst this
    exact find_eq_zero hfind _ (S.cyc h)
  have mem_todo : ∀ {d : ℕ × ℕ}, d ∈ addTodo th u v w todo ↔
      (d = (w, v) ∨ d = (u, w) ∨ d ∈ todo) ∧ free (addFace th u v w) d.1 d.2 = true := by
    intro d; simp only [addTodo, List.mem_filter, List.mem_cons]
  have mem_th : ∀ {a b c}, (a, b, c) ∈ addFace th u v w ↔
      (a = u ∧ b = v ∧ c = w) ∨ (a = v ∧ b = w ∧ c = u) ∨ (a = w ∧ b = u ∧ c = v) ∨ (a, b, c) ∈ th := by
    intro a b c; simp only [addFace, List.mem_cons, Prod.mk.injEq]
  -- a dart is outer, has a face, or is free
  have tri : ∀ a b, isOut a b = true ∨ (∃ x, (a, b, x) ∈ addFace th u v w) ∨
      free (addFace th u v w) a b = true := by
    intro a b
    rcases e : isOut a b with _ | _
    · rcases e' : find (addFace th u v w) a b with _ | x
      · exact Or.inr (Or.inr (free_iff.2 ⟨e, e'⟩))
      · exact Or.inr (Or.inl ⟨x, find_eq_succ e'⟩)
    · exact Or.inl rfl
  have hS : ∀ {d}, d ∈ todo → d ∈ (u, v) :: todo := fun h => List.mem_cons_of_mem _ h
  refine ⟨w, hw, huw, hvw, free_iff.2 ⟨hout' hv' hk2 a2 _ hF2, nofind hf1⟩,
    free_iff.2 ⟨hout' hk2 hu' a3 _ hF3, nofind hf2⟩, f', hk' ▸ ?_⟩
  refine ⟨hside, hdisc, hinj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- lt
    intro a b c h
    rcases mem_th.1 h with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | h
    · exact hu'
    · exact hv'
    · exact hk2
    · have := S.lt h; omega
  · -- face
    intro a b c h
    rcases mem_th.1 h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h
    · exact hF
    · exact hF2
    · exact hF3
    · exact hface h
  · -- cyc
    intro a b c h
    rcases mem_th.1 h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h
    · exact mem_th.2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact mem_th.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · exact mem_th.2 (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact mem_th.2 (Or.inr (Or.inr (Or.inr (S.cyc h))))
  · -- closed
    intro a b c h
    have old : ∀ {a b : ℕ}, (isOut a b = true ∨ ∃ x, (a, b, x) ∈ th) → isOut a b = true ∨
        (∃ x, (a, b, x) ∈ addFace th u v w) ∨ (a, b) ∈ addTodo th u v w todo := by
      rintro a b (h | ⟨x, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨x, mem_th.2 (Or.inr (Or.inr (Or.inr h)))⟩)
    have new : ∀ {a b : ℕ}, ((a, b) = (w, v) ∨ (a, b) = (u, w) ∨ (a, b) ∈ todo) → isOut a b = true ∨
        (∃ x, (a, b, x) ∈ addFace th u v w) ∨ (a, b) ∈ addTodo th u v w todo := by
      intro a b h
      rcases tri a b with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (mem_todo.2 ⟨h, h'⟩))
    rcases mem_th.1 h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h
    · exact old (S.trev hmem)
    · exact new (Or.inl rfl)
    · exact new (Or.inr (Or.inl rfl))
    · rcases S.closed h with h | h | h
      · exact old (Or.inl h)
      · exact old (Or.inr h)
      · rcases List.mem_cons.1 h with h | h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr (Or.inl ⟨w, mem_th.2 (Or.inl ⟨rfl, rfl, rfl⟩)⟩)
        · exact new (Or.inr (Or.inr h))
  · -- start
    intro s
    rcases S.start s with ⟨x, h⟩ | h
    · exact Or.inl ⟨x, mem_th.2 (Or.inr (Or.inr (Or.inr h)))⟩
    · rcases List.mem_cons.1 h with h | h
      · simp only [Prod.mk.injEq] at h
        exact Or.inl ⟨w, mem_th.2 (Or.inl ⟨h.1, h.2, rfl⟩)⟩
      · rcases tri s (s + 1 : Fin 3) with h' | h' | h'
        · rw [(free_iff.1 (S.tfree (hS h))).1] at h'; exact absurd h' (by simp)
        · exact Or.inl h'
        · exact Or.inr (mem_todo.2 ⟨Or.inr (Or.inr h), h'⟩)
  · -- tlt
    intro a b h
    rcases (mem_todo.1 h).1 with h | h | h
    · simp only [Prod.mk.injEq] at h; rw [h.1, h.2]; exact ⟨hk2, hv'⟩
    · simp only [Prod.mk.injEq] at h; rw [h.1, h.2]; exact ⟨hu', hk2⟩
    · have := S.tlt (hS h); omega
  · -- tadj
    intro a b h
    rcases (mem_todo.1 h).1 with h | h | h
    · simp only [Prod.mk.injEq] at h; rw [h.1, h.2]; exact M.symm a2
    · simp only [Prod.mk.injEq] at h; rw [h.1, h.2]; exact M.symm a3
    · obtain ⟨h1, h2⟩ := S.tlt (hS h)
      rw [hold _ h1, hold _ h2]; exact S.tadj (hS h)
  · -- tfree
    intro a b h; exact (mem_todo.1 h).2
  · -- trev
    intro a b h
    rcases (mem_todo.1 h).1 with h | h | h
    · simp only [Prod.mk.injEq] at h; rw [h.1, h.2]; exact Or.inr ⟨u, mem_th.2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    · simp only [Prod.mk.injEq] at h; rw [h.1, h.2]
      exact Or.inr ⟨v, mem_th.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
    · rcases S.trev (hS h) with h | ⟨x, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, mem_th.2 (Or.inr (Or.inr (Or.inr h)))⟩
  · -- nodup
    have hn := List.nodup_append.1 S.nodup
    have n1 : ∀ {a b : ℕ}, (∀ c, (a, b, c) ∉ th) → (a, b) ∉ th.map (fun t => (t.1, t.2.1)) := by
      intro a b h hm
      obtain ⟨⟨a', b', c⟩, ht, e⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact h c ht
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · simp only [addFace, List.map_cons]
      refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨n1 hf2, hn.1⟩⟩⟩
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact huv (Prod.mk.inj h).1
        rcases List.mem_cons.1 h with h | h
        · exact huw (Prod.mk.inj h).1.symm
        · exact n1 (find_eq_zero hfind) h
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact hvw (Prod.mk.inj h).1.symm
        · exact n1 hf1 h
    · refine List.Nodup.filter _ ?_
      have hnt := List.nodup_cons.1 hn.2.1
      refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hnt.2⟩⟩
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact huw (Prod.mk.inj h).1
        · rcases S.trev (hS h) with h | ⟨x, h⟩
          · rw [hout' hv' hk2 a2 _ hF2] at h; exact absurd h (by simp)
          · exact hf1 x h
      · intro h
        rcases S.trev (hS h) with h | ⟨x, h⟩
        · rw [hout' hk2 hu' a3 _ hF3] at h; exact absurd h (by simp)
        · exact hf2 x h
    · intro d hd d' hd' e
      subst e
      obtain ⟨⟨a, b, c⟩, ht, e⟩ := List.mem_map.1 hd
      subst e
      exact find_eq_zero (free_iff.1 (mem_todo.1 hd').2).2 c ht

end Search.State

/-- **The search is complete.** -/
theorem Search.search_sound (M : Model n φ r) {leaf : Faces → Bool} : ∀ (fuel : ℕ) (k : ℕ) (th : Faces)
    (todo : List (ℕ × ℕ)) (f : ℕ → Node n), State M f k th todo → search n leaf fuel k th todo = true →
    ∃ f th, State M f n th [] ∧ leaf th = true
  | 0, _, _, _, _, _, h => by simp [search] at h
  | _ + 1, k, th, [], f, S, h => by
    obtain rfl := S.complete
    simp only [search, Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd (blt_iff.1 h) (lt_irrefl _)
    · exact ⟨f, th, S, h⟩
  | fuel + 1, k, th, (u, v) :: todo, f, S, h => by
    obtain ⟨w, hw, h1, h2, h3, h4, f', S'⟩ := S.step
    simp only [search, List.all_eq_true] at h
    have h := h w (List.mem_range.2 hw)
    simp only [Bool.or_eq_true, beq_iff, Bool.not_eq_true', h1, h2, h3, h4, false_or,
      Bool.true_eq_false] at h
    rcases h with h | h
    · have := S'.length_le
      have := blt_iff.1 h
      omega
    · exact search_sound M fuel _ _ _ f' S' h

/-- **Every model is one of the leaves of the search**, up to the names of the discs. -/
theorem Search.run_sound (M : Model n φ r) {leaf : Faces → Bool} (h : run n leaf = true) :
    ∃ f th, State M f n th [] ∧ leaf th = true := by
  refine search_sound M _ 0 [] _ (fun a => if h : a < 3 then .inl ⟨a, h⟩ else .inl 0) ?_ h
  have hs : ∀ s : Fin 3, M.Adj (.inl s) (.inl (s + 1)) := fun s => by obtain ⟨w, hw⟩ := M.side s; exact M.adj hw
  refine ⟨fun s => by simp, by simp, ?_, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb e
    simp only [zero_add] at ha hb
    simpa [ha, hb] using e
  · intro s; right; revert s; decide
  · intro u v h; simp at h; omega
  · intro u v h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs 0
    · exact hs 1
    · exact hs 2
  · intro u v h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro u v h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl (by decide)
  · decide

end Malfatti
