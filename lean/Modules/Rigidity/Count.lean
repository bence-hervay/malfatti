import Modules.Rigidity.Flex
import Modules.Rigidity.CornerRegion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Counting contacts of an optimal packing

Let `P` be an optimal packing whose discs all have positive radius. By `Packing.Optimal.flex_eq_zero`
the linearised contact equations have only the trivial solution. The unknowns are three per disc
(two centre coordinates and the radius), and there is one equation per contact, so rank–nullity gives

* `Packing.Optimal.three_mul_le_contacts`: `3 n ≤ #side contacts + #disc contacts`;
* `Packing.Optimal.three_mul_card_le`: more generally, for every set `K` of discs,
  `3 |K| ≤ #(side contacts of discs in K) + #(disc contacts meeting K)` (move only the discs of `K`);
* `Packing.Optimal.three_le_contactCount`: every single disc has at least three contacts.

The contact sets are Finsets so that later case analyses can count them:
* `P.sideContacts : Finset (Fin n × Fin 3)`: pairs (disc `i`, side `k`) with `i` touching `k`;
* `P.discContacts : Finset (Fin n × Fin n)`: pairs `(i, j)` with `i < j` and the two discs touching.

Independently of optimality, a disc touching all three sides is the incircle, and two discs of a
packing cannot both be the incircle, so `#side contacts ≤ 2 n + 1` (`Packing.card_sideContacts_le`).
-/

namespace Malfatti

namespace Packing

variable {T : Triangle} {n : ℕ}

open Variational Rigid

/-! ### The contact sets -/

open Classical in
/-- The **side contacts** of `P`: pairs (disc `i`, side `k`) such that disc `i` touches side `k`. -/
noncomputable def sideContacts (P : Packing T n) : Finset (Fin n × Fin 3) :=
  Finset.univ.filter fun p => TouchesSide T (P.disc p.1) p.2

open Classical in
/-- The **disc contacts** of `P`: pairs `(i, j)` with `i < j` such that discs `i` and `j` touch. -/
noncomputable def discContacts (P : Packing T n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ Touches (P.disc p.1) (P.disc p.2)

open Classical in
/-- The sides touched by disc `i`. -/
noncomputable def sidesOf (P : Packing T n) (i : Fin n) : Finset (Fin 3) :=
  Finset.univ.filter fun k => TouchesSide T (P.disc i) k

open Classical in
/-- The other discs touched by disc `i`. -/
noncomputable def neighbours (P : Packing T n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j ≠ i ∧ Touches (P.disc i) (P.disc j)

lemma mem_sideContacts {P : Packing T n} {p : Fin n × Fin 3} :
    p ∈ P.sideContacts ↔ TouchesSide T (P.disc p.1) p.2 := by
  simp [sideContacts]

lemma mem_discContacts {P : Packing T n} {p : Fin n × Fin n} :
    p ∈ P.discContacts ↔ p.1 < p.2 ∧ Touches (P.disc p.1) (P.disc p.2) := by
  simp [discContacts]

lemma mem_sidesOf {P : Packing T n} {i : Fin n} {k : Fin 3} :
    k ∈ P.sidesOf i ↔ TouchesSide T (P.disc i) k := by
  simp [sidesOf]

lemma mem_neighbours {P : Packing T n} {i j : Fin n} :
    j ∈ P.neighbours i ↔ j ≠ i ∧ Touches (P.disc i) (P.disc j) := by
  simp [neighbours]

/-! ### The linearised contact map -/

/-- The linearised contact map of the discs in `K`. A vector `w = (dx, dy, dr)` of velocities is sent
to the linearised side equations `⟪u_k, dc_i⟫ + dr_i` of the side contacts of discs in `K`, the
linearised disc equations `⟪c_j - c_i, dc_j - dc_i⟫ - (r_i + r_j)(dr_i + dr_j)` of the disc contacts
meeting `K`, and the velocities of the discs outside `K`. -/
noncomputable def contactMap (P : Packing T n) (K : Finset (Fin n)) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) →ₗ[ℝ]
      ((P.sideContacts.filter (fun p => p.1 ∈ K) → ℝ) ×
        (P.discContacts.filter (fun p => p.1 ∈ K ∨ p.2 ∈ K) → ℝ)) ×
      ((↥(Kᶜ) → ℝ) × (↥(Kᶜ) → ℝ) × (↥(Kᶜ) → ℝ)) where
  toFun w :=
    ((fun s => (T.normal s.1.2).1 * w.1 s.1.1 + (T.normal s.1.2).2 * w.2.1 s.1.1 + w.2.2 s.1.1,
      fun d => ((P.disc d.1.2).x - (P.disc d.1.1).x) * (w.1 d.1.2 - w.1 d.1.1)
        + ((P.disc d.1.2).y - (P.disc d.1.1).y) * (w.2.1 d.1.2 - w.2.1 d.1.1)
        - ((P.disc d.1.1).r + (P.disc d.1.2).r) * (w.2.2 d.1.1 + w.2.2 d.1.2)),
     (fun i => w.1 i.1, fun i => w.2.1 i.1, fun i => w.2.2 i.1))
  map_add' w w' := by
    refine Prod.ext (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)) ?_
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    · rfl
  map_smul' c w := by
    refine Prod.ext (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)) ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · rfl

/-- **Rigidity, linear-algebra form.** For an optimal packing with positive radii, the linearised
contact map of every set of discs `K` (with the other discs held fixed) is injective. -/
theorem Optimal.contactMap_injective {P : Packing T n} (hP : P.Optimal)
    (hr : ∀ i, 0 < (P.disc i).r) (K : Finset (Fin n)) : Function.Injective (P.contactMap K) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hS' : ∀ s, (P.contactMap K w).1.1 s = 0 := fun s => by rw [hw]; rfl
  have hD' : ∀ d, (P.contactMap K w).1.2 d = 0 := fun d => by rw [hw]; rfl
  have hx' : ∀ i, (P.contactMap K w).2.1 i = 0 := fun i => by rw [hw]; rfl
  have hy' : ∀ i, (P.contactMap K w).2.2.1 i = 0 := fun i => by rw [hw]; rfl
  have hz' : ∀ i, (P.contactMap K w).2.2.2 i = 0 := fun i => by rw [hw]; rfl
  simp only [contactMap, LinearMap.coe_mk, AddHom.coe_mk] at hS' hD' hx' hy' hz'
  -- the discs outside `K` do not move
  have off : ∀ i, i ∉ K → w.1 i = 0 ∧ w.2.1 i = 0 ∧ w.2.2 i = 0 := fun i hi =>
    ⟨hx' ⟨i, Finset.mem_compl.2 hi⟩, hy' ⟨i, Finset.mem_compl.2 hi⟩, hz' ⟨i, Finset.mem_compl.2 hi⟩⟩
  -- so `w` is a flex of `P`
  have hflex : P.IsFlex (fun i => (w.1 i, w.2.1 i)) w.2.2 := by
    constructor
    · intro i k hk
      simp only [dot]
      by_cases hi : i ∈ K
      · exact hS' ⟨(i, k), Finset.mem_filter.2 ⟨mem_sideContacts.2 hk, hi⟩⟩
      · obtain ⟨a, b, c⟩ := off i hi
        rw [a, b, c]; ring
    · intro i j hij ht
      rcases lt_or_gt_of_ne hij with h | h
      · by_cases hK : i ∈ K ∨ j ∈ K
        · have := hD' ⟨(i, j), Finset.mem_filter.2 ⟨mem_discContacts.2 ⟨h, ht⟩, hK⟩⟩
          simp only at this ⊢
          linarith
        · push Not at hK
          obtain ⟨a, b, c⟩ := off i hK.1
          obtain ⟨a', b', c'⟩ := off j hK.2
          simp only [a, b, c, a', b', c']; ring
      · by_cases hK : j ∈ K ∨ i ∈ K
        · have := hD' ⟨(j, i), Finset.mem_filter.2 ⟨mem_discContacts.2 ⟨h, touches_symm ht⟩, hK⟩⟩
          simp only at this ⊢
          linear_combination this
        · push Not at hK
          obtain ⟨a, b, c⟩ := off i hK.2
          obtain ⟨a', b', c'⟩ := off j hK.1
          simp only [a, b, c, a', b', c']; ring
  obtain ⟨hdc, hdr⟩ := hP.flex_eq_zero hr hflex
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact congrArg Prod.fst (congrFun hdc i)
  · exact congrArg Prod.snd (congrFun hdc i)
  · exact congrFun hdr i

/-! ### Counting -/

/-- **Local contact count.** In an optimal packing with positive radii, for every set `K` of discs,
`3 |K|` is at most the number of side contacts of discs in `K` plus the number of disc contacts with
at least one disc in `K`. -/
theorem Optimal.three_mul_card_le {P : Packing T n} (hP : P.Optimal)
    (hr : ∀ i, 0 < (P.disc i).r) (K : Finset (Fin n)) :
    3 * K.card ≤ (P.sideContacts.filter (fun p => p.1 ∈ K)).card
      + (P.discContacts.filter (fun p => p.1 ∈ K ∨ p.2 ∈ K)).card := by
  have h := LinearMap.finrank_le_finrank_of_injective (hP.contactMap_injective hr K)
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Fintype.card_coe] at h
  have hc : Kᶜ.card = n - K.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hK : K.card ≤ n := by simpa using K.card_le_univ
  omega

/-- **Global contact count.** An optimal packing of `n` discs with positive radii has at least `3 n`
contacts: `3 n ≤ #side contacts + #disc contacts`. -/
theorem Optimal.three_mul_le_contacts {P : Packing T n} (hP : P.Optimal)
    (hr : ∀ i, 0 < (P.disc i).r) :
    3 * n ≤ P.sideContacts.card + P.discContacts.card := by
  have h := hP.three_mul_card_le hr Finset.univ
  simpa using h

/-- **Every disc has at least three contacts.** In an optimal packing with positive radii, each disc
touches at least three sides and discs in total. -/
theorem Optimal.three_le_contactCount {P : Packing T n} (hP : P.Optimal)
    (hr : ∀ i, 0 < (P.disc i).r) (i : Fin n) :
    3 ≤ (P.sidesOf i).card + (P.neighbours i).card := by
  have h := hP.three_mul_card_le hr {i}
  rw [Finset.card_singleton] at h
  have h1 : (P.sideContacts.filter (fun p => p.1 ∈ ({i} : Finset (Fin n)))).card
      ≤ (P.sidesOf i).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      rw [Finset.mem_singleton] at hp2
      simp only [Finset.mem_coe]
      rw [mem_sidesOf, ← hp2]; exact mem_sideContacts.1 hp1
    · have hp2 := Finset.mem_singleton.1 (Finset.mem_filter.1 hp).2
      have hq2 := Finset.mem_singleton.1 (Finset.mem_filter.1 hq).2
      exact Prod.ext (hp2.trans hq2.symm) hpq
  have h2 : (P.discContacts.filter (fun p => p.1 ∈ ({i} : Finset (Fin n)) ∨
      p.2 ∈ ({i} : Finset (Fin n)))).card ≤ (P.neighbours i).card := by
    refine Finset.card_le_card_of_injOn (fun p => if p.1 = i then p.2 else p.1)
      (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hlt, ht⟩ := mem_discContacts.1 hp1
      simp only [Finset.mem_singleton] at hp2
      simp only [Finset.mem_coe]
      rw [mem_neighbours]
      rcases hp2 with e | e
      · rw [ite_eq_left e]
        refine ⟨fun h => ?_, by rw [← e]; exact ht⟩
        rw [e, h] at hlt; exact lt_irrefl _ hlt
      · have hne : p.1 ≠ i := by intro h; rw [h, e] at hlt; exact lt_irrefl _ hlt
        rw [ite_eq_right hne]
        exact ⟨hne, by rw [← e]; exact touches_symm ht⟩
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
      have hpl := (mem_discContacts.1 hp1).1
      have hql := (mem_discContacts.1 hq1).1
      simp only [Finset.mem_singleton] at hp2 hq2
      simp only at hpq
      rcases hp2 with e | e <;> rcases hq2 with e' | e'
      · rw [ite_eq_left e, ite_eq_left e'] at hpq
        exact Prod.ext (e.trans e'.symm) hpq
      · exfalso
        have hne : q.1 ≠ i := by intro h; rw [h, e'] at hql; exact lt_irrefl _ hql
        rw [ite_eq_left e, ite_eq_right hne] at hpq
        rw [e, hpq] at hpl
        rw [e'] at hql
        exact lt_irrefl _ (hpl.trans hql)
      · exfalso
        have hne : p.1 ≠ i := by intro h; rw [h, e] at hpl; exact lt_irrefl _ hpl
        rw [ite_eq_right hne, ite_eq_left e'] at hpq
        rw [e', ← hpq] at hql
        rw [e] at hpl
        exact lt_irrefl _ (hpl.trans hql)
      · have hne : p.1 ≠ i := by intro h; rw [h, e] at hpl; exact lt_irrefl _ hpl
        have hne' : q.1 ≠ i := by intro h; rw [h, e'] at hql; exact lt_irrefl _ hql
        rw [ite_eq_right hne, ite_eq_right hne'] at hpq
        exact Prod.ext hpq (e.trans e'.symm)
  omega

/-! ### Side contacts: at most one disc touches all three sides -/

lemma card_sideContacts (P : Packing T n) :
    P.sideContacts.card = ∑ i, (P.sidesOf i).card := by
  classical
  rw [sideContacts, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sidesOf, Finset.card_filter]

lemma card_sidesOf_le (P : Packing T n) (i : Fin n) : (P.sidesOf i).card ≤ 3 := by
  simpa using (P.sidesOf i).card_le_univ

/-- A disc touching three sides is the incircle. -/
lemma eq_incircle_of_card_sidesOf (P : Packing T n) {i : Fin n} (h : (P.sidesOf i).card = 3) :
    P.disc i = Triangle.incircle := by
  have hu : P.sidesOf i = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h)
  exact T.eq_incircle_of_touches_all fun k => mem_sidesOf.1 (hu ▸ Finset.mem_univ k)

/-- Two different discs of a packing cannot both touch all three sides. -/
lemma card_sidesOf_le_two (P : Packing T n) {i i₀ : Fin n} (hne : i ≠ i₀)
    (h₀ : (P.sidesOf i₀).card = 3) : (P.sidesOf i).card ≤ 2 := by
  by_contra hlt
  have h3 : (P.sidesOf i).card = 3 := le_antisymm (P.card_sidesOf_le i) (by omega)
  have hno : (P.disc i).NoOverlap (P.disc i₀) := P.noOverlap hne
  rw [P.eq_incircle_of_card_sidesOf h3, P.eq_incircle_of_card_sidesOf h₀] at hno
  norm_num [Disc.NoOverlap, Triangle.incircle] at hno

/-- **Side contacts are at most `2 n + 1`**: only the incircle touches three sides. -/
theorem card_sideContacts_le (P : Packing T n) : P.sideContacts.card ≤ 2 * n + 1 := by
  rw [card_sideContacts]
  by_cases h : ∃ i₀, (P.sidesOf i₀).card = 3
  · obtain ⟨i₀, h₀⟩ := h
    calc ∑ i, (P.sidesOf i).card ≤ ∑ i : Fin n, (2 + if i = i₀ then 1 else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : i = i₀
          · subst hi; simp [P.card_sidesOf_le i]
          · simp [hi, P.card_sidesOf_le_two hi h₀]
      _ = 2 * n + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [mul_comm]
  · push Not at h
    calc ∑ i, (P.sidesOf i).card ≤ ∑ _i : Fin n, 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := P.card_sidesOf_le i
          have := h i
          omega
      _ ≤ 2 * n + 1 := by simp [mul_comm]

/-- Without the incircle every disc touches at most two sides, so `#side contacts ≤ 2 n`. -/
theorem card_sideContacts_le_of_ne_incircle (P : Packing T n)
    (h : ∀ i, P.disc i ≠ Triangle.incircle) : P.sideContacts.card ≤ 2 * n := by
  rw [card_sideContacts]
  calc ∑ i, (P.sidesOf i).card ≤ ∑ _i : Fin n, 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h3 := P.card_sidesOf_le i
        have hne : (P.sidesOf i).card ≠ 3 := fun e => h i (P.eq_incircle_of_card_sidesOf e)
        omega
    _ = 2 * n := by simp [mul_comm]

/-! ### Disc contacts: at most one per pair -/

/-- **Disc contacts are at most `n choose 2`.** -/
theorem card_discContacts_le (P : Packing T n) : P.discContacts.card ≤ n.choose 2 := by
  classical
  have h := Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))
    (s := P.discContacts) (t := Finset.univ.powersetCard 2) ?_ ?_
  · simpa [Finset.card_powersetCard] using h
  · intro p hp
    have hlt := (mem_discContacts.1 hp).1
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact Finset.card_pair hlt.ne
  · intro p hp q hq hpq
    have hp' := (mem_discContacts.1 hp).1
    have hq' := (mem_discContacts.1 hq).1
    simp only at hpq
    have a1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← hpq]; simp
    have a2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← hpq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2
    rw [Fin.lt_def] at hp' hq'
    rcases a1 with e1 | e1 <;> rcases a2 with e2 | e2 <;>
      simp only [Fin.ext_iff] at e1 e2 <;>
      first | exact Prod.ext (Fin.ext e1) (Fin.ext e2) | (exfalso; omega)

/-! ### Handshake: each disc contact is counted at both of its discs -/

/-- **Handshake lemma.** The neighbour counts add up to twice the number of disc contacts. -/
theorem sum_card_neighbours (P : Packing T n) :
    ∑ i, (P.neighbours i).card = 2 * P.discContacts.card := by
  classical
  set O : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 ≠ p.2 ∧ Touches (P.disc p.1) (P.disc p.2) with hO_def
  have hO : O.card = ∑ i, (P.neighbours i).card := by
    rw [hO_def, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neighbours, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i ≠ j ∧ Touches (P.disc i) (P.disc j)
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2⟩]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2⟩)]
  have hU : O = P.discContacts ∪ P.discContacts.image Prod.swap := by
    ext p
    simp only [hO_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, mem_discContacts]
    constructor
    · rintro ⟨hne, ht⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr ⟨p.swap, ⟨h, touches_symm ht⟩, Prod.swap_swap p⟩
    · rintro (⟨h, ht⟩ | ⟨q, ⟨h, ht⟩, rfl⟩)
      · exact ⟨h.ne, ht⟩
      · exact ⟨h.ne', touches_symm ht⟩
  have hD : Disjoint P.discContacts (P.discContacts.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp'
    exact lt_asymm (mem_discContacts.1 hp).1 (mem_discContacts.1 hq).1
  rw [← hO, hU, Finset.card_union_of_disjoint hD,
    Finset.card_image_of_injective _ Prod.swap_injective]
  ring

/-! ### Discs by number of touched sides -/

/-- A disc touching two sides is a corner disc. -/
lemma exists_eq_cornerDisc_of_card_sidesOf (P : Packing T n) {i : Fin n}
    (h : (P.sidesOf i).card = 2) : ∃ c, P.disc i = T.cornerDisc c (P.disc i).r := by
  obtain ⟨k, l, hkl, hs⟩ := Finset.card_eq_two.1 h
  exact T.exists_eq_cornerDisc (mem_sidesOf.1 (hs ▸ Finset.mem_insert_self k {l}))
    (mem_sidesOf.1 (hs ▸ by simp)) hkl

end Packing

end Malfatti
