import Modules.Cores.Similarity
import Modules.Cores.Overlap

/-!
# A core that loses is not in an optimal packing

Let `I` be the discs of an optimal packing in some region, described by a core `L`. If `LosesIn` holds for the nodes around the region, the discs in `I` have less area than
some other `N = |I|` discs. If these can be placed in the region (`Placed`), the packing was not optimal (`Packing.Optimal.not_losesIn`).
-/

namespace Malfatti

open LVec Packing Variational

namespace Cores

variable {T : Triangle} {n : ℕ} {P : Packing T n}

variable (P) in
/-- There are discs with the radii `g` that overlap neither each other nor any node of `P` outside of `I`. -/
def Placed (I : Set (Node n)) (g : List ℝ) : Prop :=
  ∃ (α : Type) (δ : α → Disc) (l : List α), l.Nodup ∧ g = l.map (fun a => (δ a).r) ∧
    (∀ a ∈ l, 0 < (δ a).r ∧ ∀ z ∉ I, ip (P.nodeVec z) (ofDisc (δ a)) ≤ -1) ∧ ∀ a ∈ l, ∀ b ∈ l, a ≠ b → (δ a).NoOverlap (δ b)

open Classical in
/-- Replace the discs in `I` by the discs that were placed there. -/
lemma Placed.exists_packing (hr : ∀ i, 0 < (P.disc i).r) {I : Set (Node n)} (hI : ∀ s, .inl s ∉ I) {g : List ℝ} (h : Placed P I g)
    (hlen : g.length = I.ncard) : ∃ Q : Packing T n, Q.area = ∑ i, (if .inr i ∈ I then 0 else (P.disc i).r ^ 2) + (g.map (· ^ 2)).sum := by
  obtain ⟨α, δ, l, hnod, rfl, hδ, hne⟩ := h
  rw [List.length_map] at hlen
  let β := {i : Fin n // (.inr i : Node n) ∉ I} ⊕ Fin l.length
  have hcard : Fintype.card β = Fintype.card (Fin n) := by
    have h1 : I.ncard = Fintype.card {i : Fin n // (.inr i : Node n) ∈ I} := by
      have e : I = Sum.inr '' {i : Fin n | (.inr i : Node n) ∈ I} := by
        ext z
        rcases z with s | i
        · simp [hI s]
        · simp
      rw [← Nat.card_eq_fintype_card]
      conv_lhs => rw [e, Set.ncard_image_of_injective _ Sum.inr_injective]
      rfl
    have h2 := Fintype.card_subtype_compl fun i : Fin n => (.inr i : Node n) ∈ I
    have h3 := Fintype.card_subtype_le fun i : Fin n => (.inr i : Node n) ∈ I
    simp only [β, Fintype.card_sum, Fintype.card_fin] at h2 h3 ⊢
    rw [h2, hlen, h1]
    omega
  let e : β ≃ Fin n := Fintype.equivOfCardEq hcard
  let d : β → Disc := Sum.elim (fun i => P.disc i) (fun j => δ (l.get j))
  have hmem : ∀ j, l.get j ∈ l := fun j => List.get_mem l j
  have hcross : ∀ (i : {i : Fin n // (.inr i : Node n) ∉ I}) (j : Fin l.length), (P.disc i).NoOverlap (δ (l.get j)) := fun i j =>
    (ip_ofDisc_le_iff (hr i) (hδ _ (hmem j)).1).1 ((hδ _ (hmem j)).2 _ i.2)
  refine ⟨Packing.ofEquiv e d ?_ ?_ ?_, ?_⟩
  · rintro (i | j)
    · exact (hr i).le
    · exact (hδ _ (hmem j)).1.le
  · rintro (i | j)
    · exact P.inside i
    · exact fun s => (ip_ofSide_le_iff _ _ (hδ _ (hmem j)).1).1 ((hδ _ (hmem j)).2 (.inl s) (hI s))
  · rintro (i | j) (i' | j') hij
    · exact P.noOverlap fun h => hij (by rw [Subtype.ext h])
    · exact hcross i j'
    · exact (hcross i' j).symm
    · exact hne _ (hmem j) _ (hmem j') fun h => hij (by rw [List.nodup_iff_injective_get.1 hnod h])
  · refine (Packing.area_ofEquiv e d _ _ _).trans ?_
    rw [Fintype.sum_sum_type, List.map_map]
    congr 1
    · have h : ∀ i, (if (.inr i : Node n) ∈ I then 0 else (P.disc i).r ^ 2) = if (.inr i : Node n) ∉ I then (P.disc i).r ^ 2 else 0 := fun i => by
        by_cases hi : (.inr i : Node n) ∈ I <;> simp [hi]
      simp only [h]
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter fun i : Fin n => (.inr i : Node n) ∉ I) (by simp) fun i => (P.disc i).r ^ 2).symm
    · exact Fin.sum_univ_fun_getElem l fun a => (δ a).r ^ 2

/-- **Cores that lose do not occur.** The discs `I` between the outer nodes `o` are described by the core `L`, which loses against discs that can be placed there. -/
theorem _root_.Malfatti.Packing.Optimal.not_losesIn (hP : P.Optimal) (hr : ∀ i, 0 < (P.disc i).r) {G : Surface (Node n)}
    (hG : ∀ {u v}, G.Adj u v ↔ P.Adj u v) {o : Fin 3 → Node n} {I : Set (Node n)} {L : Leaf} {f : ℕ → Node n} {J : ℕ × ℕ × ℕ → Set (Node n)}
    (hD : G.Describes o I L f J) (hI : ∀ s, .inl s ∉ I) (hcl : ∀ z ∈ I, ∀ y, G.Adj z y → y ∈ I ∨ ∃ i, y = o i) {R : List ℝ → Prop}
    (hl : LosesIn (fun i => P.nodeVec (o i)) R L I.ncard) (hR : ∀ g, R g → Placed P I g) : False := by
  classical
  obtain ⟨E, F, τ, g, hE, he, hF, hτ, hg, hlen, hlt⟩ := hl
  obtain ⟨e, h1, h2⟩ := hD.exists_discs hcl (V := fun i => P.nodeVec (o i)) (E := E) (F := F) (τ := τ) hE he hF
  obtain ⟨Q, hQ⟩ := (hR g hg).exists_packing hr hI hlen
  let D : Fin n → Disc := fun i => if .inr i ∈ I then e (.inr i) else P.disc i
  have dI : ∀ {i}, .inr i ∈ I → D i = e (.inr i) := fun h => ite_eq_left h
  have dO : ∀ {i}, .inr i ∉ I → D i = P.disc i := fun h => ite_eq_right h
  -- a contact between a disc inside and a disc outside
  have hio : ∀ {i j : Fin n}, .inr i ∈ I → .inr j ∉ I → P.Adj (.inr i) (.inr j) → Overlap (e (.inr i)) (P.disc j) := by
    intro i j hi hj hij
    rcases (h1 _ hi).2 _ (hG.2 hij) with ⟨h, -⟩ | ⟨a, ha, h⟩
    · exact absurd h hj
    · simp only [← ha] at h; exact ((reaches_ofDisc (hr j)).1 h).symm
  have hO : P.Overlaps D := by
    refine ⟨fun i => ?_, fun i k hik => ?_, fun i j hij ht => ?_⟩
    · by_cases hi : .inr i ∈ I
      · rw [dI hi]; exact (h1 _ hi).1
      · rw [dO hi]; exact (hr i).le
    · by_cases hi : .inr i ∈ I
      · rw [dI hi]
        rcases (h1 _ hi).2 (.inl k) (hG.2 hik) with ⟨h, -⟩ | ⟨a, ha, h⟩
        · exact absurd h (hI k)
        · simp only [← ha] at h; exact (reaches_ofSide _ _).1 h
      · rw [dO hi]; exact hik.ge
    · have hov : Overlap (D i) (D j) := by
        have hadj : P.Adj (.inr i) (.inr j) := ⟨hij, ht⟩
        by_cases hi : .inr i ∈ I <;> by_cases hj : .inr j ∈ I
        · rw [dI hi, dI hj]
          rcases (h1 _ hi).2 _ (hG.2 hadj) with ⟨-, h⟩ | ⟨a, ha, h⟩
          · exact h
          · -- an outer node is not inside, but this case is harmless: use the other direction
            exfalso
            rw [ha] at hj
            rcases hD.cover _ hj with ⟨b, h3, hb, h4⟩ | ⟨t, ht, h4⟩
            · have := hD.inj b hb a (by omega) (by rw [h4, hD.outer]); omega
            · exact hD.notMem t ht a (by omega) (by rw [hD.outer]; exact h4)
        · rw [dI hi, dO hj]; exact hio hi hj hadj
        · rw [dO hi, dI hj]; exact (hio hj hi hadj.symm).symm
        · rw [dO hi, dO hj]; exact ht.ge
      unfold Overlap at hov
      linarith
  have harea := hP.area_le_of_overlap hr hO
  have hPQ := hP Q
  have hsplit : ∑ i, (D i).r ^ 2 = ∑ i, (if .inr i ∈ I then 0 else (P.disc i).r ^ 2) + ∑ z, I.indicator (fun z => (e z).r ^ 2) z := by
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin 3))) fun s _ => Set.indicator_of_notMem (hI s) _, zero_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : .inr i ∈ I
    · rw [dI hi, ite_eq_left hi, Set.indicator_of_mem hi, zero_add]
    · rw [dO hi, ite_eq_right hi, Set.indicator_of_notMem hi, add_zero]
  linarith

end Cores

end Malfatti
