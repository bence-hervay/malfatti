import Modules.Rigidity.Count
import Modules.Basic.Greedy
import Definitions.Melissen
import Mathlib.Algebra.BigOperators.Fin

/-!
# Reduction of Melissen's conjecture to rigid optimal packings

To prove `MelissenConjecture (n + 1)` from `MelissenConjecture n` it suffices to bound the area of
optimal packings of `n + 1` discs whose radii are all positive (`melissen_succ_of_pos`):

* an optimal packing exists (`Packing.exists_optimal`) and has at least the area of any packing;
* if some radius is `0`, removing that disc (`Packing.erase`) leaves `n` discs with the same area,
  which is at most `greedyArea T n ≤ greedyArea T (n + 1)` (`greedyArea_le_succ`: adding a corner
  disc to a chain packing adds area).

Such packings carry all the structure proved in `Modules.Rigidity.Flex` and `Modules.Rigidity.Count`,
bundled as `Packing.RigidOptimal`: locking, infinitesimal rigidity, `3 |K| ≤ #contacts meeting K` for
every set `K` of discs, at least three contacts per disc, and at most `2 (n + 1) + 1` side contacts.
`melissen_succ_of_rigid` is the form that the case analyses for `n = 3, 4` plug into.
-/

namespace Malfatti

open Variational

/-! ### The greedy area grows with `n` -/

/-- Chain areas grow with the allocation: more discs in each corner chain, more area. -/
lemma chainArea_mono (T : Triangle) {m m' : Fin 3 → ℕ} (h : ∀ i, m i ≤ m' i) :
    chainArea T m ≤ chainArea T m' := by
  unfold chainArea
  gcongr with i
  rw [Fin.sum_univ_eq_sum_range (fun j => (T.t i ^ 4) ^ (j + 1)) (m i),
    Fin.sum_univ_eq_sum_range (fun j => (T.t i ^ 4) ^ (j + 1)) (m' i)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (h i))
    (fun j _ _ => pow_nonneg (pow_nonneg (T.pos i).le 4) _)

/-- A chain packing has at least the area of the incircle. -/
lemma one_le_chainArea (T : Triangle) (m : Fin 3 → ℕ) : 1 ≤ chainArea T m := by
  unfold chainArea
  have : 0 ≤ ∑ i, ∑ j : Fin (m i), (T.t i ^ 4) ^ ((j : ℕ) + 1) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      pow_nonneg (pow_nonneg (T.pos i).le 4) _
  linarith

namespace Allocation

/-- Add one disc to the chain of corner `0`. -/
def bump {k : ℕ} (m : Allocation k) : Allocation (k + 1) :=
  ⟨fun i => ⟨(m.1 i : ℕ) + if i = 0 then 1 else 0, by
      have := (m.1 i).isLt; split_ifs <;> omega⟩, by
    have h := m.2
    simp only [Fin.sum_univ_three] at h ⊢
    simp
    omega⟩

lemma count_le_count_bump {k : ℕ} (m : Allocation k) (i : Fin 3) : m.count i ≤ m.bump.count i := by
  simp [count, bump]

end Allocation

/-- **The greedy area grows with the number of discs:** `greedyArea T n ≤ greedyArea T (n + 1)`. -/
theorem greedyArea_le_succ (T : Triangle) (n : ℕ) : greedyArea T n ≤ greedyArea T (n + 1) := by
  cases n with
  | zero =>
    have h1 := chainArea_le_greedyArea T (Allocation.allInFirst 0)
    have h2 := one_le_chainArea T (Allocation.allInFirst 0).count
    rw [show greedyArea T 0 = 0 from rfl]
    linarith
  | succ k =>
    rw [greedyArea_succ T k]
    exact (chainArea_mono T (Allocation.count_le_count_bump _)).trans
      (chainArea_le_greedyArea T _)

/-! ### Removing a disc -/

namespace Packing

variable {T : Triangle} {n : ℕ}

/-- The packing with disc `i` removed. -/
def erase (P : Packing T (n + 1)) (i : Fin (n + 1)) : Packing T n where
  disc j := P.disc (i.succAbove j)
  radius_nonneg _ := P.radius_nonneg _
  inside _ := P.inside _
  noOverlap _ _ h := P.noOverlap (Fin.succAbove_right_injective.ne h)

lemma area_erase (P : Packing T (n + 1)) (i : Fin (n + 1)) :
    P.area = (P.disc i).r ^ 2 + (P.erase i).area := by
  unfold area erase
  exact Fin.sum_univ_succAbove _ i

/-- The structure that rigidity gives an optimal packing with positive radii. Every field is a
theorem about such packings (see `Packing.Optimal.rigidOptimal`); the structure only bundles them
for the case analyses. -/
structure RigidOptimal (P : Packing T n) : Prop where
  optimal : P.Optimal
  r_pos : ∀ i, 0 < (P.disc i).r
  /-- Full locking: the contact normals of each disc lie in no closed half-plane. -/
  locked : ∀ i (v : ℝ × ℝ), v.1 ^ 2 + v.2 ^ 2 ≠ 0 →
    (∃ k, TouchesSide T (P.disc i) k ∧ 0 < dot (T.normal k) v) ∨
    (∃ j, j ≠ i ∧ Touches (P.disc i) (P.disc j) ∧
      0 < ((P.disc j).x - (P.disc i).x) * v.1 + ((P.disc j).y - (P.disc i).y) * v.2)
  /-- Infinitesimal rigidity. -/
  flex : ∀ dc dr, P.IsFlex dc dr → dc = 0 ∧ dr = 0
  /-- At least `3 n` contacts. -/
  count : 3 * n ≤ P.sideContacts.card + P.discContacts.card
  /-- At least `3 |K|` contacts meet any set `K` of discs. -/
  count_local : ∀ K : Finset (Fin n), 3 * K.card ≤ (P.sideContacts.filter (fun p => p.1 ∈ K)).card
      + (P.discContacts.filter (fun p => p.1 ∈ K ∨ p.2 ∈ K)).card
  /-- At least three contacts per disc. -/
  count_disc : ∀ i, 3 ≤ (P.sidesOf i).card + (P.neighbours i).card
  /-- At most one disc (the incircle) touches three sides. -/
  side_le : P.sideContacts.card ≤ 2 * n + 1

/-- An optimal packing with positive radii has all the rigidity properties. -/
theorem Optimal.rigidOptimal {P : Packing T n} (hP : P.Optimal) (hr : ∀ i, 0 < (P.disc i).r) :
    P.RigidOptimal where
  optimal := hP
  r_pos := hr
  locked := hP.locked_dir
  flex _ _ hv := hP.flex_eq_zero hr hv
  count := hP.three_mul_le_contacts hr
  count_local := hP.three_mul_card_le hr
  count_disc := hP.three_le_contactCount hr
  side_le := P.card_sideContacts_le

end Packing

/-! ### The reduction -/

/-- **Reduction to positive radii.** If Melissen's conjecture holds for `n` discs, then to prove it for
`n + 1` discs it suffices to bound optimal packings whose radii are all positive. -/
theorem melissen_succ_of_pos {n : ℕ} (hn : MelissenConjecture n)
    (h : ∀ (T : Triangle) (P : Packing T (n + 1)), P.Optimal → (∀ i, 0 < (P.disc i).r) →
      P.area ≤ greedyArea T (n + 1)) : MelissenConjecture (n + 1) := by
  intro T P
  obtain ⟨Q, hQ⟩ := Packing.exists_optimal T (n + 1)
  refine (hQ P).trans ?_
  by_cases hpos : ∀ i, 0 < (Q.disc i).r
  · exact h T Q hQ hpos
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have h0 : (Q.disc i).r = 0 := le_antisymm hi (Q.radius_nonneg i)
    rw [Q.area_erase i, h0]
    have := (hn T (Q.erase i)).trans (greedyArea_le_succ T n)
    simpa using this

/-- **Reduction to rigid optima.** If Melissen's conjecture holds for `n` discs, then to prove it for
`n + 1` discs it suffices to bound the packings with all the rigidity properties
(`Packing.RigidOptimal`): optimal, positive radii, locked, infinitesimally rigid, with the contact
counts. -/
theorem melissen_succ_of_rigid {n : ℕ} (hn : MelissenConjecture n)
    (h : ∀ (T : Triangle) (P : Packing T (n + 1)), P.RigidOptimal → P.area ≤ greedyArea T (n + 1)) :
    MelissenConjecture (n + 1) :=
  melissen_succ_of_pos hn fun T P hP hr => h T P (hP.rigidOptimal hr)

/-- `n = 3` reduces to `n = 2` and rigid optimal packings of three discs (`h2`, Melissen's conjecture
for two discs, gives the zero-radius case). -/
theorem melissen_three_of_rigid (h2 : MelissenConjecture 2)
    (h : ∀ (T : Triangle) (P : Packing T 3), P.RigidOptimal → P.area ≤ greedyArea T 3) :
    MelissenConjecture 3 :=
  melissen_succ_of_rigid h2 h

/-- `n = 4` reduces to `n = 3` and rigid optimal packings of four discs. -/
theorem melissen_four_of_rigid (h3 : MelissenConjecture 3)
    (h : ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal → P.area ≤ greedyArea T 4) :
    MelissenConjecture 4 :=
  melissen_succ_of_rigid h3 h

end Malfatti
