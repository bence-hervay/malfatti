import Modules.Cores.Fill

/-!
# Overlapping discs for a core with stacked discs in its faces

`Surface.Describes.exists_discs`: let the core `L` describe the nodes `I` of a surface between the outer nodes `o`, and let `E`, `F`, `τ` be the discs in the definition of
`LosesIn`: `E a` for the node `a` of the core and `F t` for the face `t`. Then there is a disc for every node in `I`, so that these discs overlap along all contacts and
reach the outer nodes, and their area is at most the bound in `LosesIn`.
-/

namespace Malfatti

namespace Cores

/-- Reaching the node `a` of a core: an outer node, or the disc `E a`. -/
def reach (V : Fin 3 → LVec) (E : ℕ → Disc) (a : ℕ) (D : Disc) : Prop :=
  if h : a < 3 then Reaches (V ⟨a, h⟩) D else Overlap (E a) D

lemma reach_outer {V : Fin 3 → LVec} {E : ℕ → Disc} {a : ℕ} {D : Disc} (h : a < 3) : reach V E a D ↔ Reaches (V ⟨a, h⟩) D := by
  unfold reach; rw [dite_eq_left h]

lemma reach_inner {V : Fin 3 → LVec} {E : ℕ → Disc} {a : ℕ} {D : Disc} (h : 3 ≤ a) : reach V E a D ↔ Overlap (E a) D := by
  unfold reach; rw [dite_eq_right (not_lt.2 h)]

variable {ι : Type*} [Fintype ι] {G : Surface ι}

namespace Surface.Describes

variable {o : Fin 3 → ι} {I : Set ι} {L : Leaf} {f : ℕ → ι} {J : ℕ × ℕ × ℕ → Set ι}

open Classical in
/-- A sum over the region is a sum over the core and over its faces. -/
lemma sum_indicator (hD : G.Describes o I L f J) (g : ι → ℝ) :
    ∑ z, I.indicator g z = ∑ i ∈ Finset.range L.k, g (f (i + 3)) + ∑ t ∈ L.faces.toFinset, ∑ z, (J t).indicator g z := by
  have h1 : ∀ i, g (f (i + 3)) = ∑ z, if f (i + 3) = z then g z else 0 := fun i => by simp
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_comm (s := L.faces.toFinset), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ I
  · rw [Set.indicator_of_mem hz]
    rcases hD.cover z hz with ⟨a, h3, ha, rfl⟩ | ⟨t, ht, hzt⟩
    · obtain ⟨i, rfl⟩ : ∃ i, a = i + 3 := ⟨a - 3, by omega⟩
      rw [Finset.sum_eq_single i, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
      · intro t ht
        exact Set.indicator_of_notMem (hD.notMem t (List.mem_toFinset.1 ht) _ ha) _
      · intro j hj hji
        refine ite_eq_right fun e => hji ?_
        have := hD.inj _ (by have := Finset.mem_range.1 hj; omega) _ ha e
        omega
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [Finset.sum_eq_zero, zero_add, Finset.sum_eq_single t, Set.indicator_of_mem hzt]
      · intro t' ht' hne
        exact Set.indicator_of_notMem (Set.disjoint_right.1 (hD.disj t' (List.mem_toFinset.1 ht') t ht hne) hzt) _
      · intro h; exact absurd (List.mem_toFinset.2 ht) h
      · intro i hi
        refine ite_eq_right fun e => hD.notMem t ht (i + 3) (by have := Finset.mem_range.1 hi; omega) (e ▸ hzt)
  · rw [Set.indicator_of_notMem hz, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro t ht
      exact Set.indicator_of_notMem (fun h => hz (hD.sub t (List.mem_toFinset.1 ht) h)) _
    · intro i hi
      exact ite_eq_right fun e => hz (by rw [← e]; exact hD.mem _ (by omega) (by have := Finset.mem_range.1 hi; omega))

/-- **Overlapping discs for a core whose faces are filled with stacked discs.** -/
theorem exists_discs (hD : G.Describes o I L f J) (hcl : ∀ z ∈ I, ∀ y, G.Adj z y → y ∈ I ∨ ∃ i, y = o i) {V : Fin 3 → LVec} {E : ℕ → Disc}
    {F : ℕ × ℕ × ℕ → Fill} {τ : ℝ} (hE : ∀ a, 3 ≤ a → a < L.k + 3 → 0 ≤ (E a).r)
    (he : ∀ e ∈ L.edges, (3 ≤ e.2 → reach V E e.1 (E e.2)) ∧ (e.2 < 3 → reach V E e.2 (E e.1)))
    (hF : ∀ t ∈ L.faces, (F t).Valid (reach V E t.1) (reach V E t.2.1) (reach V E t.2.2) ∧ (F t).LeafLe τ) :
    ∃ e : ι → Disc, (∀ z ∈ I, 0 ≤ (e z).r ∧ ∀ y, G.Adj z y → (y ∈ I ∧ Overlap (e z) (e y)) ∨ ∃ i, y = o i ∧ Reaches (V i) (e z)) ∧
      ∑ z, I.indicator (fun z => (e z).r ^ 2) z
        ≤ ((List.range L.k).map fun i => (E (i + 3)).r ^ 2).sum + (I.ncard - L.k : ℕ) * τ + (L.faces.map fun t => (F t).extra τ).sum := by
  classical
  -- what reaching a node means
  let R : ι → Disc → Prop := fun y D => ∀ b < L.k + 3, f b = y → reach V E b D
  have hR : ∀ b < L.k + 3, R (f b) = reach V E b := fun b hb => by
    funext D
    exact propext ⟨fun h => h b hb rfl, fun h c hc e => by rw [hD.inj c hc b hb e]; exact h⟩
  -- the discs in the faces
  have hex : ∀ t, ∃ e : ι → Disc, t ∈ L.faces → (∀ z ∈ J t, 0 ≤ (e z).r ∧ ∀ y, G.Adj z y → (y ∈ J t ∧ Overlap (e z) (e y)) ∨
      ((y = f t.1 ∨ y = f t.2.1 ∨ y = f t.2.2) ∧ R y (e z))) ∧ ∑ z, (J t).indicator (fun z => (e z).r ^ 2 - τ) z ≤ (F t).extra τ := by
    intro t
    by_cases ht : t ∈ L.faces
    · obtain ⟨l1, l2, l3⟩ := hD.face_lt t ht
      obtain ⟨e, h1, h2⟩ := stacked_exists_discs (hD.stacked t ht) R (F t) (by rw [hR _ l1, hR _ l2, hR _ l3]; exact (hF t ht).1) (hF t ht).2
        (hD.closed t ht)
      exact ⟨e, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => E 0, fun h => absurd h ht⟩
  choose d hd using hex
  let e : ι → Disc := fun z => if h : ∃ a, 3 ≤ a ∧ a < L.k + 3 ∧ f a = z then E h.choose else
    if h : ∃ t ∈ L.faces, z ∈ J t then d h.choose z else E 0
  have ecore : ∀ a, 3 ≤ a → a < L.k + 3 → e (f a) = E a := fun a h3 ha => by
    have h : ∃ b, 3 ≤ b ∧ b < L.k + 3 ∧ f b = f a := ⟨a, h3, ha, rfl⟩
    have := hD.inj _ h.choose_spec.2.1 a ha h.choose_spec.2.2
    simp only [e, dite_eq_left h, this]
  have eface : ∀ t ∈ L.faces, ∀ z ∈ J t, e z = d t z := fun t ht z hz => by
    have h1 : ¬ ∃ a, 3 ≤ a ∧ a < L.k + 3 ∧ f a = z := fun ⟨a, _, ha, h⟩ => hD.notMem t ht a ha (h ▸ hz)
    have h2 : ∃ t ∈ L.faces, z ∈ J t := ⟨t, ht, hz⟩
    have h3 : h2.choose = t := by
      by_contra hne
      exact Set.disjoint_left.1 (hD.disj _ h2.choose_spec.1 t ht hne) h2.choose_spec.2 hz
    simp only [e, dite_eq_right h1, dite_eq_left h2, h3]
  -- a disc in a face reaches the corners of the face
  have hcorner : ∀ t ∈ L.faces, ∀ z ∈ J t, ∀ y, G.Adj z y → y ∉ J t → ∃ b < L.k + 3, y = f b ∧ reach V E b (e z) := by
    intro t ht z hz y hy hyt
    obtain ⟨l1, l2, l3⟩ := hD.face_lt t ht
    rcases ((hd t ht).1 z hz).2 y hy with ⟨h, -⟩ | ⟨h, hRy⟩
    · exact absurd h hyt
    · rw [eface t ht z hz]
      rcases h with rfl | rfl | rfl
      · exact ⟨_, l1, rfl, hRy _ l1 rfl⟩
      · exact ⟨_, l2, rfl, hRy _ l2 rfl⟩
      · exact ⟨_, l3, rfl, hRy _ l3 rfl⟩
  -- the edges of the core
  have hedge : ∀ a b, 3 ≤ a → a < L.k + 3 → b < L.k + 3 → G.Adj (f a) (f b) → reach V E b (E a) := by
    intro a b h3 ha hb hab
    rcases hD.edge a ha b hb hab with h | h | h
    · by_cases hb3 : b < 3
      · exact (he _ h).2 hb3
      · have := (he _ h).1 (not_lt.1 hb3)
        rw [reach_inner h3] at this
        rw [reach_inner (not_lt.1 hb3)]; exact this.symm
    · exact (he _ h).1 h3
    · omega
  refine ⟨e, fun z hz => ?_, ?_⟩
  · rcases hD.cover z hz with ⟨a, h3, ha, rfl⟩ | ⟨t, ht, hzt⟩
    · -- a node of the core
      rw [ecore a h3 ha]
      refine ⟨hE a h3 ha, fun y hy => ?_⟩
      rcases hcl _ hz y hy with hyI | ⟨i, rfl⟩
      · refine Or.inl ⟨hyI, ?_⟩
        rcases hD.cover y hyI with ⟨b, h3', hb, rfl⟩ | ⟨t, ht, hyt⟩
        · rw [ecore b h3' hb]
          have := hedge a b h3 ha hb hy
          rw [reach_inner h3'] at this
          exact this.symm
        · obtain ⟨b, hb, e1, h⟩ := hcorner t ht y hyt _ (G.symm hy) (hD.notMem t ht a ha)
          rw [← hD.inj a ha b hb e1, reach_inner h3] at h
          exact h
      · have := hedge a i h3 ha (by omega) (by rw [hD.outer]; exact hy)
        exact Or.inr ⟨i, rfl, (reach_outer i.2).1 this⟩
    · -- a disc in a face
      refine ⟨by rw [eface t ht z hzt]; exact ((hd t ht).1 z hzt).1, fun y hy => ?_⟩
      by_cases hyt : y ∈ J t
      · refine Or.inl ⟨hD.sub t ht hyt, ?_⟩
        rw [eface t ht z hzt, eface t ht y hyt]
        rcases ((hd t ht).1 z hzt).2 y hy with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · obtain ⟨l1, l2, l3⟩ := hD.face_lt t ht
          rcases h with rfl | rfl | rfl
          · exact absurd hyt (hD.notMem t ht _ l1)
          · exact absurd hyt (hD.notMem t ht _ l2)
          · exact absurd hyt (hD.notMem t ht _ l3)
      · obtain ⟨b, hb, rfl, h⟩ := hcorner t ht z hzt y hy hyt
        by_cases hb3 : b < 3
        · exact Or.inr ⟨⟨b, hb3⟩, hD.outer ⟨b, hb3⟩, (reach_outer hb3).1 h⟩
        · have hb3 := not_lt.1 hb3
          rw [reach_inner hb3] at h
          exact Or.inl ⟨hD.mem b hb3 hb, by rw [ecore b hb3 hb]; exact h.symm⟩
  · -- the area
    have hcard : (I.ncard : ℝ) = L.k + ∑ t ∈ L.faces.toFinset, ∑ z, (J t).indicator (fun _ => (1 : ℝ)) z := by
      have := hD.sum_indicator fun _ => (1 : ℝ)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
      rw [← this, Set.ncard_eq_toFinset_card' I]
      simp [Set.indicator_apply]
    have hle : L.k ≤ I.ncard := by
      have : (L.k : ℝ) ≤ I.ncard := by
        rw [hcard]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun z _ => Set.indicator_nonneg (fun _ _ => zero_le_one) z)
      exact_mod_cast this
    rw [hD.sum_indicator, Nat.cast_sub hle, hcard, add_sub_cancel_left, ← List.sum_toFinset _ hD.nodup, Finset.sum_mul, add_assoc,
      ← Finset.sum_add_distrib]
    refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun t ht => ?_)
    · rw [Finset.sum_congr rfl fun i hi => by rw [ecore (i + 3) (by omega) (by have := Finset.mem_range.1 hi; omega)]]
      rfl
    · have ht := List.mem_toFinset.1 ht
      have h1 := (hd t ht).2
      have h2 : ∑ z, (J t).indicator (fun z => (d t z).r ^ 2 - τ) z
          = ∑ z, (J t).indicator (fun z => (e z).r ^ 2) z - (∑ z, (J t).indicator (fun _ => (1 : ℝ)) z) * τ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ∈ J t
        · simp only [Set.indicator_of_mem hz, eface t ht z hz]; ring
        · simp only [Set.indicator_of_notMem hz]; ring
      rw [h2] at h1
      linarith

end Surface.Describes

end Cores

end Malfatti
