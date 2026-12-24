import Modules.Cores.Defs
import Modules.General.Gasket

/-!
# Stacked discs, and overlapping discs for a filled core

* `stacked_mem_gasket`: stacked discs of a packing in a gap are discs of the gasket.
* `stacked_exists_discs`: let the nodes `J` be stacked between `u`, `v`, `w`, and let `F : Fill` be discs that reach what is around them. Then there is a disc
  for every node in `J`, so that these discs overlap along all contacts and reach the outer nodes. Together they have at most the area `|J| τ + F.extra τ`: a node of the stack
  uses the disc of `F` at its position, and below a leaf all nodes use copies of this leaf.
* `Surface.Describes.exists_discs` (in `Core.lean`): the same for a core whose faces are filled with stacked discs.
* `Fill.map`: moving all discs of a `Fill`.
-/

namespace Malfatti

open Packing

namespace Cores

lemma Overlap.symm {D E : Disc} (h : Overlap D E) : Overlap E D := by unfold Overlap at *; linarith

lemma overlap_self (D : Disc) : Overlap D D := by
  unfold Overlap; nlinarith [sq_nonneg (D.r + D.r)]

/-! ### Stacked discs are gasket discs -/

/-- **Stacked discs in a gap of a packing are discs of the gasket.** -/
theorem stacked_mem_gasket {T : Triangle} {n : ℕ} {P : Packing T n} {G : Surface (Node n)} (hG : ∀ {u v}, G.Adj u v → P.Adj u v)
    (hr : ∀ i, 0 < (P.disc i).r) {u v w : Node n} {J : Set (Node n)} (h : G.Stacked u v w J) :
    ∀ opp, P.Gap u v w opp → u ∉ J → v ∉ J → w ∉ J → (∀ s, .inl s ∉ J) → (∀ e, opp = some e → .inr e ∉ J) →
      ∀ i, (.inr i : Node n) ∈ J → P.disc i ∈ Gasket T := by
  induction h with
  | empty => intro _ _ _ _ _ _ _ i hi; exact absurd hi (Set.notMem_empty _)
  | @insert u v w d A B C h1 h2 h3 dA dB dC _ _ _ _ _ _ _ _ _ ihA ihB ihC =>
    intro opp hgap hu hv hw hs ho i hi
    have sA : A ⊆ insert d (A ∪ B ∪ C) := fun z hz => Or.inr (Or.inl (Or.inl hz))
    have sB : B ⊆ insert d (A ∪ B ∪ C) := fun z hz => Or.inr (Or.inl (Or.inr hz))
    have sC : C ⊆ insert d (A ∪ B ∪ C) := fun z hz => Or.inr (Or.inr hz)
    rcases d with s | e
    · exact absurd (Set.mem_insert _ _) (hs s)
    have a1 := (hG h1).symm
    have a2 := (hG h2).symm
    have a3 := (hG h3).symm
    have hne : some e ≠ opp := fun he => ho e he.symm (Set.mem_insert _ _)
    have right : ∀ {x : Node n} {X : Set (Node n)}, x ∉ insert (.inr e) (A ∪ B ∪ C) → X ⊆ insert (.inr e) (A ∪ B ∪ C) →
        ∀ e', x.getRight? = some e' → .inr e' ∉ X := by
      intro x X hx hX e' he' hmem
      rcases x with s | j
      · simp at he'
      · simp only [Sum.getRight?_inr, Option.some.injEq] at he'
        subst he'; exact hx (hX hmem)
    rcases hi with hi | (hi | hi) | hi
    · obtain rfl : i = e := Sum.inr_injective hi
      exact hgap.mem_gasket hr a1 a2 a3 hne
    · exact ihA _ (hgap.insert a1 a2 a3 hne) (fun h => hu (sA h)) (fun h => hv (sA h)) dA (fun s h => hs s (sA h)) (right hw sA) i hi
    · exact ihB _ (hgap.rotate.insert a2 a3 a1 hne) (fun h => hv (sB h)) (fun h => hw (sB h)) dB (fun s h => hs s (sB h)) (right hu sB) i hi
    · exact ihC _ (hgap.rotate.rotate.insert a3 a1 a2 hne) (fun h => hw (sC h)) (fun h => hu (sC h)) dC (fun s h => hs s (sC h))
        (right hv sC) i hi

/-! ### Discs for stacked nodes -/

namespace Fill

lemma extra_nonneg (τ : ℝ) : ∀ F : Fill, 0 ≤ F.extra τ
  | leaf _ => le_refl 0
  | node E a b c => by
    have := extra_nonneg τ a
    have := extra_nonneg τ b
    have := extra_nonneg τ c
    have := le_max_left 0 (E.r ^ 2 - τ)
    unfold extra; linarith

/-- Move all discs. -/
def map (φ : Disc → Disc) : Fill → Fill
  | leaf E => leaf (φ E)
  | node E a b c => node (φ E) (a.map φ) (b.map φ) (c.map φ)

lemma Valid.map {φ : Disc → Disc} (h0 : ∀ E, 0 ≤ E.r → 0 ≤ (φ E).r) (ho : ∀ D E, Overlap D E → Overlap (φ D) (φ E)) :
    ∀ {F : Fill} {p q s p' q' s' : Disc → Prop}, (∀ E, p E → p' (φ E)) → (∀ E, q E → q' (φ E)) → (∀ E, s E → s' (φ E)) →
      F.Valid p q s → (F.map φ).Valid p' q' s'
  | leaf E, _, _, _, _, _, _, hp, hq, hs, ⟨h1, h2, h3, h4⟩ => ⟨h0 E h1, hp E h2, hq E h3, hs E h4⟩
  | node E _ _ _, _, _, _, _, _, _, hp, hq, hs, ⟨⟨h1, h2, h3, h4⟩, ha, hb, hc⟩ =>
    ⟨⟨h0 E h1, hp E h2, hq E h3, hs E h4⟩, Valid.map h0 ho hp hq (ho E) ha, Valid.map h0 ho hq hs (ho E) hb, Valid.map h0 ho hs hp (ho E) hc⟩

lemma LeafLe.map {φ : Disc → Disc} {c τ : ℝ} (hφ : ∀ E, (φ E).r = E.r * c) : ∀ {F : Fill}, F.LeafLe τ → (F.map φ).LeafLe (τ * c ^ 2)
  | leaf E, h => by
    show (φ E).r ^ 2 ≤ τ * c ^ 2
    rw [hφ, mul_pow]; exact mul_le_mul_of_nonneg_right h (sq_nonneg c)
  | node _ _ _ _, ⟨h1, h2, h3⟩ => ⟨h1.map hφ, h2.map hφ, h3.map hφ⟩

lemma extra_map {φ : Disc → Disc} {c : ℝ} (τ : ℝ) (hφ : ∀ E, (φ E).r = E.r * c) : ∀ F : Fill, (F.map φ).extra (τ * c ^ 2) = F.extra τ * c ^ 2
  | leaf E => by simp [map, extra]
  | node E a b d => by
    simp only [map, extra, extra_map τ hφ a, extra_map τ hφ b, extra_map τ hφ d, hφ]
    have : max 0 ((E.r * c) ^ 2 - τ * c ^ 2) = max 0 (E.r ^ 2 - τ) * c ^ 2 := by
      rw [max_mul_of_nonneg _ _ (sq_nonneg c), zero_mul, sub_mul, mul_pow]
    rw [this]; ring

end Fill

variable {ι : Type*} [Fintype ι] {G : Surface ι}

/-- **Overlapping discs for stacked nodes.** `R y` says what it means to reach the node `y`. -/
theorem stacked_exists_discs {u v w : ι} {J : Set ι} (h : G.Stacked u v w J) {τ : ℝ} :
    ∀ (R : ι → Disc → Prop) (F : Fill), F.Valid (R u) (R v) (R w) → F.LeafLe τ → (∀ z ∈ J, ∀ y, G.Adj z y → y ∈ J ∨ y = u ∨ y = v ∨ y = w) →
      ∃ e : ι → Disc, (∀ z ∈ J, 0 ≤ (e z).r ∧ ∀ y, G.Adj z y → (y ∈ J ∧ Overlap (e z) (e y)) ∨ ((y = u ∨ y = v ∨ y = w) ∧ R y (e z))) ∧
        ∑ z, J.indicator (fun z => (e z).r ^ 2 - τ) z ≤ F.extra τ := by
  classical
  induction h with
  | empty => exact fun R F _ _ _ => ⟨fun _ => ⟨0, 0, 0⟩, by simp, by simpa using F.extra_nonneg τ⟩
  | @insert u v w d A B C h1 h2 h3 dA dB dC hAB hBC hAC cA cB cC _ _ _ ihA ihB ihC =>
    intro R F hF hL hc
    cases F with
    | leaf E =>
      -- all nodes use copies of `E`
      obtain ⟨h0, hu, hv, hw⟩ := hF
      refine ⟨fun _ => E, fun z hz => ⟨h0, fun y hy => ?_⟩, Finset.sum_nonpos fun z _ => ?_⟩
      · rcases hc z hz y hy with hy | hy
        · exact Or.inl ⟨hy, overlap_self E⟩
        · refine Or.inr ⟨hy, ?_⟩
          rcases hy with rfl | rfl | rfl <;> assumption
      · exact Set.indicator_nonpos (fun _ _ => sub_nonpos.2 hL) z
    | node E a b c =>
      obtain ⟨⟨h0, hu, hv, hw⟩, ha, hb, hc'⟩ := hF
      have nu := (G.ne h1).symm
      have nv := (G.ne h2).symm
      have nw := (G.ne h3).symm
      let R' := Function.update R d (Overlap E)
      have Rd : R' d = Overlap E := Function.update_self ..
      have Ru : ∀ {x}, x ≠ d → R' x = R x := fun h => Function.update_of_ne h ..
      obtain ⟨eA, hA, sA⟩ := ihA R' a (by rw [Ru nu, Ru nv, Rd]; exact ha) hL.1 cA
      obtain ⟨eB, hB, sB⟩ := ihB R' b (by rw [Ru nv, Ru nw, Rd]; exact hb) hL.2.1 cB
      obtain ⟨eC, hC, sC⟩ := ihC R' c (by rw [Ru nw, Ru nu, Rd]; exact hc') hL.2.2 cC
      let e : ι → Disc := fun z => if z = d then E else if z ∈ A then eA z else if z ∈ B then eB z else eC z
      have ed : e d = E := ite_eq_left rfl
      have eA' : ∀ {z}, z ∈ A → e z = eA z := fun {z} hz => by
        have : z ≠ d := fun h => dA (h ▸ hz)
        simp only [e, this, hz, ite_true, ite_false]
      have eB' : ∀ {z}, z ∈ B → e z = eB z := fun {z} hz => by
        have h1 : z ≠ d := fun h => dB (h ▸ hz)
        have h2 : z ∉ A := fun h => Set.disjoint_left.1 hAB h hz
        simp only [e, h1, h2, hz, ite_true, ite_false]
      have eC' : ∀ {z}, z ∈ C → e z = eC z := fun {z} hz => by
        have h1 : z ≠ d := fun h => dC (h ▸ hz)
        have h2 : z ∉ A := fun h => Set.disjoint_left.1 hAC h hz
        have h3 : z ∉ B := fun h => Set.disjoint_left.1 hBC h hz
        simp only [e, h1, h2, h3, ite_false]
      -- one part of the stack, between `x`, `y` and `d`
      have part : ∀ {x y : ι} {X : Set ι} {eX : ι → Disc}, (x = u ∨ x = v ∨ x = w) → (y = u ∨ y = v ∨ y = w) → X ⊆ insert d (A ∪ B ∪ C) → d ∉ X →
          (∀ {z}, z ∈ X → e z = eX z) →
          (∀ z ∈ X, 0 ≤ (eX z).r ∧ ∀ t, G.Adj z t → (t ∈ X ∧ Overlap (eX z) (eX t)) ∨ ((t = x ∨ t = y ∨ t = d) ∧ R' t (eX z))) →
          (∀ z ∈ X, 0 ≤ (e z).r ∧ ∀ t, G.Adj z t → (t ∈ insert d (A ∪ B ∪ C) ∧ Overlap (e z) (e t)) ∨ ((t = u ∨ t = v ∨ t = w) ∧ R t (e z)))
          ∧ ∀ z ∈ X, G.Adj d z → Overlap E (e z) := by
        intro x y X eX hx hy hX hdX heX h
        refine ⟨fun z hz => ⟨heX hz ▸ (h z hz).1, fun t ht => ?_⟩, fun z hz hd => ?_⟩
        · rcases (h z hz).2 t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hX h1, by rw [heX hz, heX h1]; exact h2⟩
          · by_cases htd : t = d
            · subst htd
              rw [Rd] at h2
              exact Or.inl ⟨Set.mem_insert _ _, by rw [heX hz, ed]; exact h2.symm⟩
            · rw [Ru htd] at h2
              refine Or.inr ⟨?_, by rw [heX hz]; exact h2⟩
              rcases h1 with rfl | rfl | h1
              · exact hx
              · exact hy
              · exact absurd h1 htd
        · rcases (h z hz).2 d (G.symm hd) with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd h1 hdX
          · rw [Rd] at h2; rw [heX hz]; exact h2
      obtain ⟨pA, qA⟩ := part (Or.inl rfl) (Or.inr (Or.inl rfl)) (fun z hz => Or.inr (Or.inl (Or.inl hz))) dA eA' hA
      obtain ⟨pB, qB⟩ := part (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (fun z hz => Or.inr (Or.inl (Or.inr hz))) dB eB' hB
      obtain ⟨pC, qC⟩ := part (Or.inr (Or.inr rfl)) (Or.inl rfl) (fun z hz => Or.inr (Or.inr hz)) dC eC' hC
      refine ⟨e, fun z hz => ?_, ?_⟩
      · rcases hz with rfl | (hz | hz) | hz
        · refine ⟨ed ▸ h0, fun y hy => ?_⟩
          rw [ed]
          rcases hc z (Set.mem_insert _ _) y hy with hy' | hy'
          · refine Or.inl ⟨hy', ?_⟩
            rcases hy' with rfl | (hy' | hy') | hy'
            · exact absurd rfl (G.ne hy)
            · exact qA y hy' hy
            · exact qB y hy' hy
            · exact qC y hy' hy
          · refine Or.inr ⟨hy', ?_⟩
            rcases hy' with rfl | rfl | rfl <;> assumption
        · exact pA z hz
        · exact pB z hz
        · exact pC z hz
      · have hABC : Disjoint (A ∪ B) C := Set.disjoint_union_left.2 ⟨hAC, hBC⟩
        have hd : Disjoint {d} (A ∪ B ∪ C) := Set.disjoint_singleton_left.2 (by rintro ((h | h) | h) <;> contradiction)
        have cong : ∀ {X : Set ι} {eX : ι → Disc}, (∀ {z}, z ∈ X → e z = eX z) →
            X.indicator (fun z => (e z).r ^ 2 - τ) = X.indicator (fun z => (eX z).r ^ 2 - τ) := fun {X eX} h =>
          Set.indicator_congr fun z hz => by rw [h hz]
        have hsum : ∑ z, (insert d (A ∪ B ∪ C)).indicator (fun z => (e z).r ^ 2 - τ) z
            = (E.r ^ 2 - τ) + ∑ z, A.indicator (fun z => (eA z).r ^ 2 - τ) z + ∑ z, B.indicator (fun z => (eB z).r ^ 2 - τ) z
              + ∑ z, C.indicator (fun z => (eC z).r ^ 2 - τ) z := by
          rw [Set.insert_eq, Set.indicator_union_of_disjoint hd, Set.indicator_union_of_disjoint hABC, Set.indicator_union_of_disjoint hAB,
            cong eA', cong eB', cong eC']
          simp only [Finset.sum_add_distrib, Set.indicator_singleton, Finset.sum_pi_single', Finset.mem_univ, ite_true, ed]
          ring
        rw [hsum, Fill.extra]
        have := le_max_right 0 (E.r ^ 2 - τ)
        linarith

end Cores

end Malfatti
