import Modules.CaseTree.Leaves
import Modules.CaseTree.Pattern
import Mathlib.Data.Fin.Tuple.Sort

/-!
# From packings to patterns

The contact pattern `patOf P` of a packing of four discs (`Modules.CaseTree.Pattern`), and the facts that
connect it with the geometry:

* `sd_iff`, `ad_iff`: the bits of `patOf P` say which discs touch which sides and each other;
* `adm_patOf`: a rigid optimal packing has an admissible pattern (the counts of `Modules.Rigidity.Count`);
* `exists_sorted`: relabelling the discs, we may assume the side masks are sorted; the relabelled packing
  is again rigid optimal and has the same area.
-/

namespace Malfatti

namespace Four

open Variational Classical

variable {T : Triangle}

/-! ### The pattern of a packing -/

/-- The side mask of disc `i`: bit `k` is set if disc `i` touches side `k`. -/
noncomputable def maskOf (P : Packing T 4) (i : Fin 4) : ℕ :=
  (decide (TouchesSide T (P.disc i) 0)).toNat + 2 * (decide (TouchesSide T (P.disc i) 1)).toNat +
    4 * (decide (TouchesSide T (P.disc i) 2)).toNat

/-- The contact pattern of a packing of four discs. -/
noncomputable def patOf (P : Packing T 4) : Pat where
  s0 := maskOf P 0
  s1 := maskOf P 1
  s2 := maskOf P 2
  s3 := maskOf P 3
  e01 := decide (Touches (P.disc 0) (P.disc 1))
  e02 := decide (Touches (P.disc 0) (P.disc 2))
  e03 := decide (Touches (P.disc 0) (P.disc 3))
  e12 := decide (Touches (P.disc 1) (P.disc 2))
  e13 := decide (Touches (P.disc 1) (P.disc 3))
  e23 := decide (Touches (P.disc 2) (P.disc 3))

lemma testBit_bits (b0 b1 b2 : Bool) :
    (b0.toNat + 2 * b1.toNat + 4 * b2.toNat).testBit 0 = b0 ∧
      (b0.toNat + 2 * b1.toNat + 4 * b2.toNat).testBit 1 = b1 ∧
      (b0.toNat + 2 * b1.toNat + 4 * b2.toNat).testBit 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

lemma mask_patOf (P : Packing T 4) (i : Fin 4) : (patOf P).mask i = maskOf P i := by
  fin_cases i <;> rfl

lemma maskOf_lt (P : Packing T 4) (i : Fin 4) : maskOf P i < 8 := by
  unfold maskOf
  cases decide (TouchesSide T (P.disc i) 0) <;> cases decide (TouchesSide T (P.disc i) 1) <;>
    cases decide (TouchesSide T (P.disc i) 2) <;> decide

lemma sd_patOf (P : Packing T 4) (i : Fin 4) (k : Fin 3) :
    (patOf P).sd i k = decide (TouchesSide T (P.disc i) k) := by
  have h := testBit_bits (decide (TouchesSide T (P.disc i) 0)) (decide (TouchesSide T (P.disc i) 1))
    (decide (TouchesSide T (P.disc i) 2))
  rw [Pat.sd, mask_patOf, maskOf]
  fin_cases k
  exacts [h.1, h.2.1, h.2.2]

/-- Bit `(i, k)` of the pattern: disc `i` touches side `k`. -/
lemma sd_iff (P : Packing T 4) (i : Fin 4) (k : Fin 3) :
    (patOf P).sd i k = true ↔ TouchesSide T (P.disc i) k := by
  rw [sd_patOf, decide_eq_true_iff]

lemma touches_comm' {D E : Disc} : Touches D E ↔ Touches E D :=
  ⟨Rigid.touches_symm, Rigid.touches_symm⟩

private lemma iff_ne {i j : Fin 4} (hij : i ≠ j) {p q : Prop} (h : p ↔ q) : p ↔ i ≠ j ∧ q :=
  ⟨fun hp => ⟨hij, h.1 hp⟩, fun h' => h.2 h'.2⟩

private lemma iff_eq {i : Fin 4} {q : Prop} : false = true ↔ i ≠ i ∧ q := by simp

/-- Bit `{i, j}` of the pattern: discs `i ≠ j` touch. -/
lemma ad_iff (P : Packing T 4) :
    ∀ i j : Fin 4, (patOf P).ad i j = true ↔ i ≠ j ∧ Touches (P.disc i) (P.disc j)
  | 0, 0 => iff_eq
  | 1, 1 => iff_eq
  | 2, 2 => iff_eq
  | 3, 3 => iff_eq
  | 0, 1 => iff_ne (by decide) decide_eq_true_iff
  | 0, 2 => iff_ne (by decide) decide_eq_true_iff
  | 0, 3 => iff_ne (by decide) decide_eq_true_iff
  | 1, 2 => iff_ne (by decide) decide_eq_true_iff
  | 1, 3 => iff_ne (by decide) decide_eq_true_iff
  | 2, 3 => iff_ne (by decide) decide_eq_true_iff
  | 1, 0 => iff_ne (by decide) (decide_eq_true_iff.trans touches_comm')
  | 2, 0 => iff_ne (by decide) (decide_eq_true_iff.trans touches_comm')
  | 3, 0 => iff_ne (by decide) (decide_eq_true_iff.trans touches_comm')
  | 2, 1 => iff_ne (by decide) (decide_eq_true_iff.trans touches_comm')
  | 3, 1 => iff_ne (by decide) (decide_eq_true_iff.trans touches_comm')
  | 3, 2 => iff_ne (by decide) (decide_eq_true_iff.trans touches_comm')

/-! ### The rigidity counts -/

lemma toNat_decide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

lemma nsides_patOf (P : Packing T 4) (i : Fin 4) : (patOf P).nsides i = (P.sidesOf i).card := by
  rw [Packing.sidesOf, Finset.card_filter, Fin.sum_univ_three, Pat.nsides, sd_patOf, sd_patOf,
    sd_patOf, toNat_decide, toNat_decide, toNat_decide]

lemma card_side_filter (P : Packing T 4) (K : Finset (Fin 4)) :
    (P.sideContacts.filter fun p => p.1 ∈ K).card = ∑ i, if i ∈ K then (P.sidesOf i).card else 0 := by
  rw [Packing.sideContacts, Finset.filter_filter, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ K
  · simp only [hi, and_true, ite_true]
    rw [Packing.sidesOf, Finset.card_filter]
  · simp [hi]

lemma card_disc_filter (P : Packing T 4) (K : Finset (Fin 4)) :
    (P.discContacts.filter fun p => p.1 ∈ K ∨ p.2 ∈ K).card =
      ∑ i, ∑ j, if (i < j ∧ Touches (P.disc i) (P.disc j)) ∧ (i ∈ K ∨ j ∈ K) then 1 else 0 := by
  rw [Packing.discContacts, Finset.filter_filter, Finset.card_filter, Fintype.sum_prod_type]

/-- The local count for the set of discs coded by `m`. -/
lemma locOK_patOf (P : Packing T 4) (hP : P.RigidOptimal) (m : ℕ) : (patOf P).locOK m = true := by
  set K : Finset (Fin 4) := Finset.univ.filter fun i => Pat.inK m i = true with hKdef
  have hK : ∀ i, i ∈ K ↔ Pat.inK m i = true := fun i => by simp [K]
  have h := hP.count_local K
  rw [card_side_filter, card_disc_filter] at h
  have hc : K.card = Pat.cK m := by
    rw [hKdef, Finset.card_filter, Fin.sum_univ_four, Pat.cK]
    cases Pat.inK m 0 <;> cases Pat.inK m 1 <;> cases Pat.inK m 2 <;> cases Pat.inK m 3 <;> rfl
  have hs1 : ∀ i, (if i ∈ K then (P.sidesOf i).card else 0) =
      cond (Pat.inK m i) ((patOf P).nsides i) 0 := fun i => by
    rw [nsides_patOf]
    cases h : Pat.inK m i
    · have : i ∉ K := by rw [hK, h]; decide
      simp [this]
    · have : i ∈ K := by rw [hK, h]
      simp [this]
  have hs : (∑ i, if i ∈ K then (P.sidesOf i).card else 0) = (patOf P).sK m := by
    rw [Fin.sum_univ_four, hs1, hs1, hs1, hs1]; rfl
  have hd1 : ∀ i j, i < j → (if (i < j ∧ Touches (P.disc i) (P.disc j)) ∧ (i ∈ K ∨ j ∈ K) then 1 else 0)
      = ((Pat.inK m i || Pat.inK m j) && (patOf P).ad i j).toNat := fun i j hij => by
    have ha := ad_iff P i j
    have hne : i ≠ j := ne_of_lt hij
    cases h1 : Pat.inK m i <;> cases h2 : Pat.inK m j <;> cases h3 : (patOf P).ad i j <;>
      simp_all
  have hd0 : ∀ i j, ¬ i < j →
      (if (i < j ∧ Touches (P.disc i) (P.disc j)) ∧ (i ∈ K ∨ j ∈ K) then 1 else 0) = 0 :=
    fun i j hij => by simp [hij]
  have hd : (∑ i, ∑ j, if (i < j ∧ Touches (P.disc i) (P.disc j)) ∧ (i ∈ K ∨ j ∈ K) then 1 else 0)
      = (patOf P).dK m := by
    simp only [Fin.sum_univ_four]
    rw [hd0 0 0 (by decide), hd1 0 1 (by decide), hd1 0 2 (by decide), hd1 0 3 (by decide),
      hd0 1 0 (by decide), hd0 1 1 (by decide), hd1 1 2 (by decide), hd1 1 3 (by decide),
      hd0 2 0 (by decide), hd0 2 1 (by decide), hd0 2 2 (by decide), hd1 2 3 (by decide),
      hd0 3 0 (by decide), hd0 3 1 (by decide), hd0 3 2 (by decide), hd0 3 3 (by decide)]
    have e1 : (patOf P).ad 0 1 = (patOf P).e01 := rfl
    have e2 : (patOf P).ad 0 2 = (patOf P).e02 := rfl
    have e3 : (patOf P).ad 0 3 = (patOf P).e03 := rfl
    have e4 : (patOf P).ad 1 2 = (patOf P).e12 := rfl
    have e5 : (patOf P).ad 1 3 = (patOf P).e13 := rfl
    have e6 : (patOf P).ad 2 3 = (patOf P).e23 := rfl
    simp only [Pat.dK, add_zero, zero_add, e1, e2, e3, e4, e5, e6]
    omega
  rw [hc, hs, hd] at h
  simpa [Pat.locOK, Nat.ble_eq] using h

/-- At most one disc touches three sides. -/
lemma oneInc_patOf (P : Packing T 4) : (patOf P).oneInc = true := by
  have h3 : ∀ i j, i ≠ j → (patOf P).nsides j = 3 → (patOf P).nsides i ≤ 2 := fun i j hij hj => by
    rw [nsides_patOf] at hj ⊢
    exact P.card_sidesOf_le_two hij hj
  have hb : ∀ x : ℕ, (x == 3).toNat = if x = 3 then 1 else 0 := fun x => by
    by_cases h : x = 3 <;> simp [h]
  have h01 := h3 0 1 (by decide); have h02 := h3 0 2 (by decide); have h03 := h3 0 3 (by decide)
  have h10 := h3 1 0 (by decide); have h12 := h3 1 2 (by decide); have h13 := h3 1 3 (by decide)
  have h20 := h3 2 0 (by decide); have h21 := h3 2 1 (by decide); have h23 := h3 2 3 (by decide)
  have h30 := h3 3 0 (by decide); have h31 := h3 3 1 (by decide); have h32 := h3 3 2 (by decide)
  simp only [Pat.oneInc, hb, Nat.ble_eq]
  split_ifs <;> omega

/-- **The pattern of a rigid optimal packing is admissible.** -/
theorem adm_patOf (P : Packing T 4) (hP : P.RigidOptimal) : (patOf P).adm = true := by
  simp only [Pat.adm, locOK_patOf P hP, oneInc_patOf, Bool.and_self]

/-! ### Sorting the discs -/

/-- The packing with the discs relabelled by a permutation `σ`. -/
def relabel (P : Packing T 4) (σ : Equiv.Perm (Fin 4)) : Packing T 4 :=
  Packing.ofEquiv (Equiv.refl _) (P.disc ∘ σ) (fun _ => P.radius_nonneg _) (fun _ => P.inside _)
    (by intro i j h; exact P.noOverlap (σ.injective.ne h))

lemma relabel_disc (P : Packing T 4) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (relabel P σ).disc i = P.disc (σ i) := rfl

lemma area_relabel (P : Packing T 4) (σ : Equiv.Perm (Fin 4)) : (relabel P σ).area = P.area := by
  show ∑ i, (P.disc (σ i)).r ^ 2 = ∑ i, (P.disc i).r ^ 2
  exact Equiv.sum_comp σ (fun i => (P.disc i).r ^ 2)

lemma rigidOptimal_relabel {P : Packing T 4} (hP : P.RigidOptimal) (σ : Equiv.Perm (Fin 4)) :
    (relabel P σ).RigidOptimal :=
  Packing.Optimal.rigidOptimal (fun Q => (area_relabel P σ).symm ▸ hP.optimal Q)
    (fun i => hP.r_pos (σ i))

/-- **Sorting.** Every rigid optimal packing can be relabelled so that its side masks are sorted. -/
theorem exists_sorted (P : Packing T 4) (hP : P.RigidOptimal) :
    ∃ Q : Packing T 4, Q.RigidOptimal ∧ Q.area = P.area ∧ (patOf Q).s0 ≤ (patOf Q).s1 ∧
      (patOf Q).s1 ≤ (patOf Q).s2 ∧ (patOf Q).s2 ≤ (patOf Q).s3 ∧ (patOf Q).s3 < 8 := by
  set σ := Tuple.sort (maskOf P)
  have hmono := Tuple.monotone_sort (maskOf P)
  have hm : ∀ i, maskOf (relabel P σ) i = maskOf P (σ i) := fun i => rfl
  refine ⟨relabel P σ, rigidOptimal_relabel hP σ, area_relabel P σ, ?_, ?_, ?_, ?_⟩
  · show maskOf (relabel P σ) 0 ≤ maskOf (relabel P σ) 1
    rw [hm, hm]; exact hmono (by decide)
  · show maskOf (relabel P σ) 1 ≤ maskOf (relabel P σ) 2
    rw [hm, hm]; exact hmono (by decide)
  · show maskOf (relabel P σ) 2 ≤ maskOf (relabel P σ) 3
    rw [hm, hm]; exact hmono (by decide)
  · exact maskOf_lt _ 3

end Four

end Malfatti
