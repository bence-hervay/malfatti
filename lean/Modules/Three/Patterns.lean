import Modules.Rigidity.Reduce

/-!
# Contact patterns of rigid optimal packings of three discs

For three discs the counts of `Modules.Rigidity.Count` leave few possibilities. Write `s` for the number
of side contacts and `d` for the number of disc contacts. Then `s + d ≥ 9` (rigidity), `d ≤ 3` (three
pairs), each disc touches at most three sides, and only the incircle touches three. Hence
(`Packing.RigidOptimal.three_cases`):

* **`s = 7`**: one disc is the incircle, the other two touch exactly two sides (corner discs), and at
  least two of the three pairs touch (judge's cases A and B);
* **`s = 6`, `d = 3`**: all three pairs touch, and either every disc touches exactly two sides (three
  corner discs, case D) or the discs are the incircle, a disc touching two sides and a disc touching
  one side (case C).

This is pure counting; the geometric case analysis is in `Modules.Three.Cases` (A, B),
`Modules.Three.Corner` (D) and `Modules.Three.Side` (C).
-/

namespace Malfatti

namespace Packing

variable {T : Triangle}

open Variational Rigid

/-- Three pairwise distinct elements of `Fin 3` exhaust it. -/
lemma fin3_eq_of_ne {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  revert i j k l; decide

/-- Summing a function over three distinct elements of `Fin 3` is summing it over `Fin 3`. -/
lemma sum_three_of_ne (f : Fin 3 → ℕ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    f i + f j + f k = f 0 + f 1 + f 2 := by
  have hu : ({i, j, k} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _
      ((Finset.card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩).trans (Fintype.card_fin 3).symm)
  have h : ∑ l ∈ ({i, j, k} : Finset (Fin 3)), f l = ∑ l, f l := by rw [hu]
  rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, Fin.sum_univ_three] at h
  omega

/-- Every element of `Fin 3` has two others. -/
lemma fin3_exists_others (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
  revert i; decide

/-- For three discs the disc contacts lie among the pairs `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
lemma discContacts_subset_three (P : Packing T 3) :
    P.discContacts ⊆ {(0, 1), (0, 2), (1, 2)} := by
  intro p hp
  have h := (mem_discContacts.1 hp).1
  have key : ∀ a b : Fin 3, a < b → (a, b) ∈ ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
    decide
  exact key p.1 p.2 h

lemma card_discContacts_le_three (P : Packing T 3) : P.discContacts.card ≤ 3 :=
  (Finset.card_le_card P.discContacts_subset_three).trans (by decide)

/-- If there are three disc contacts among three discs, every two discs touch. -/
lemma touches_of_card_discContacts (P : Packing T 3) (h : P.discContacts.card = 3) {i j : Fin 3}
    (hij : i ≠ j) : Touches (P.disc i) (P.disc j) := by
  have heq : P.discContacts = {(0, 1), (0, 2), (1, 2)} :=
    Finset.eq_of_subset_of_card_le P.discContacts_subset_three (by rw [h]; decide)
  have key : ∀ a b : Fin 3, a < b → (a, b) ∈ ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
    decide
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hm : (i, j) ∈ P.discContacts := heq ▸ key i j hlt
    exact (mem_discContacts.1 hm).2
  · have hm : (j, i) ∈ P.discContacts := heq ▸ key j i hlt
    exact touches_symm (mem_discContacts.1 hm).2

/-- The counting core: if disc `i` touches three sides, the other two touch two sides each and at
least two pairs touch, or all three pairs touch and the others touch two and one sides. -/
lemma RigidOptimal.three_cases_of_incircle {P : Packing T 3} (hP : P.RigidOptimal) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hi : (P.sidesOf i).card = 3) :
    ((P.sidesOf j).card = 2 ∧ (P.sidesOf k).card = 2 ∧ 2 ≤ P.discContacts.card) ∨
    (P.discContacts.card = 3 ∧ (((P.sidesOf j).card = 2 ∧ (P.sidesOf k).card = 1) ∨
      ((P.sidesOf j).card = 1 ∧ (P.sidesOf k).card = 2))) := by
  have hs := P.card_sideContacts
  have hc := hP.count
  have hd := P.card_discContacts_le_three
  have aj := P.card_sidesOf_le_two hij.symm hi
  have ak := P.card_sidesOf_le_two hik.symm hi
  have hsum := sum_three_of_ne (fun l => (P.sidesOf l).card) hij hjk hik
  rw [Fin.sum_univ_three] at hs
  omega

/-- **Contact patterns of rigid optimal packings of three discs.** Either one disc is the incircle,
the other two are corner discs (two sides each) and at least two pairs touch; or all three pairs
touch and the discs are three corner discs, or the incircle, a corner disc and a disc touching one
side. -/
theorem RigidOptimal.three_cases {P : Packing T 3} (hP : P.RigidOptimal) :
    (∃ i, P.disc i = Triangle.incircle ∧ (∀ j, j ≠ i → (P.sidesOf j).card = 2) ∧
      2 ≤ P.discContacts.card) ∨
    ((∀ i j, i ≠ j → Touches (P.disc i) (P.disc j)) ∧
      ((∀ i, (P.sidesOf i).card = 2) ∨
        ∃ i j, i ≠ j ∧ P.disc i = Triangle.incircle ∧ (P.sidesOf j).card = 2 ∧
          ∀ k, k ≠ i → k ≠ j → (P.sidesOf k).card = 1)) := by
  have hs := P.card_sideContacts
  have hc := hP.count
  have hd := P.card_discContacts_le_three
  rw [Fin.sum_univ_three] at hs
  by_cases h3 : ∃ i, (P.sidesOf i).card = 3
  · obtain ⟨i, hi⟩ := h3
    -- name the other two discs
    obtain ⟨j, k, hij, hjk, hik⟩ := fin3_exists_others i
    have hI := P.eq_incircle_of_card_sidesOf hi
    have other : ∀ l, l ≠ i → l = j ∨ l = k := fun l hl => by
      rcases fin3_eq_of_ne hij hjk hik l with h | h | h
      · exact absurd h hl
      · exact Or.inl h
      · exact Or.inr h
    rcases hP.three_cases_of_incircle hij hjk hik hi with ⟨hj, hk, hd2⟩ | ⟨hd3, hjk'⟩
    · refine Or.inl ⟨i, hI, fun l hl => ?_, hd2⟩
      rcases other l hl with rfl | rfl
      · exact hj
      · exact hk
    · refine Or.inr ⟨fun a b hab => P.touches_of_card_discContacts hd3 hab, Or.inr ?_⟩
      rcases hjk' with ⟨hj, hk⟩ | ⟨hj, hk⟩
      · refine ⟨i, j, hij, hI, hj, fun l hli hlj => ?_⟩
        rcases other l hli with rfl | rfl
        · exact absurd rfl hlj
        · exact hk
      · refine ⟨i, k, hik, hI, hk, fun l hli hlk => ?_⟩
        rcases other l hli with rfl | rfl
        · exact hj
        · exact absurd rfl hlk
  · push Not at h3
    have b : ∀ l, (P.sidesOf l).card ≤ 2 := fun l => by
      have := P.card_sidesOf_le l; have := h3 l; omega
    have b0 := b 0
    have b1 := b 1
    have b2 := b 2
    have hd3 : P.discContacts.card = 3 := by omega
    refine Or.inr ⟨fun a c hac => P.touches_of_card_discContacts hd3 hac, Or.inl fun l => ?_⟩
    rcases fin3_eq_of_ne (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) l
      with rfl | rfl | rfl <;> omega

/-! ### Four discs: the counts -/

/-- **Counts for four discs.** A rigid optimal packing of four discs has `s + d ≥ 12` with
`s ≤ 9` side contacts and `d ≤ 6` disc contacts; without the incircle `s ≤ 8`, so `d ≥ 4`. -/
theorem RigidOptimal.four_counts {P : Packing T 4} (hP : P.RigidOptimal) :
    12 ≤ P.sideContacts.card + P.discContacts.card ∧ P.sideContacts.card ≤ 9 ∧
      P.discContacts.card ≤ 6 ∧
      ((∀ i, P.disc i ≠ Triangle.incircle) → P.sideContacts.card ≤ 8) := by
  refine ⟨hP.count, hP.side_le, ?_, fun h => P.card_sideContacts_le_of_ne_incircle h⟩
  exact P.card_discContacts_le.trans (by decide)

end Packing

end Malfatti
