import Modules.General.Checker
import Modules.General.Graph
import Modules.General.TableBounds

/-!
# The maximum principle

The left side of the equation of a node increases with the labels of the neighbours and decreases with the label of the
node. So labels with angle sums less than `π` are upper bounds of the solution as soon as they are at one node
(`sup_principle`), and labels with angle sums greater than `π` are lower bounds (`sub_principle`).
-/

namespace Malfatti.Cert

open Real

variable {φ : Fin 3 → ℝ} {ℓ S : ℕ → ℝ} {nodes : List (ℕ × List (ℕ × ℕ) × List ℕ)} {N v₀ : ℕ}

/-- The angle sum increases if the differences to the neighbours do. -/
lemma angleSum_mono {x : ℕ} {ps : List (ℕ × ℕ)} {Xs : List ℕ} (h : ∀ p ∈ ps, ℓ p.1 - ℓ x ≤ S p.1 - S x) :
    angleSum φ ℓ (x, ps, Xs) ≤ angleSum φ S (x, ps, Xs) := by
  unfold angleSum
  refine add_le_add (List.sum_le_sum fun p hp => arctan_strictMono.monotone (exp_le_exp.2 ?_)) le_rfl
  exact mul_le_mul_of_nonneg_left (h p hp) (Nat.cast_nonneg _)

/-- **Upper bounds.** -/
lemma sup_principle (hN : nodes.map Prod.fst = List.range N) (hlt : ∀ nd ∈ nodes, ∀ p ∈ nd.2.1, p.1 < N)
    (hS : ∀ nd ∈ nodes, nd.1 ≠ v₀ → angleSum φ S nd < π) (hℓ : ∀ nd ∈ nodes, angleSum φ ℓ nd = π)
    (h₀ : ℓ v₀ ≤ S v₀) : ∀ x < N, ℓ x ≤ S x := by
  intro x hx
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range N) (fun x => ℓ x - S x) ⟨x, Finset.mem_range.2 hx⟩
  by_contra hcon
  have hmpos : S m < ℓ m := by have := hmax x (Finset.mem_range.2 hx); push Not at hcon; linarith
  have hne : m ≠ v₀ := by rintro rfl; exact absurd h₀ (not_le.2 hmpos)
  obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 (hN ▸ List.mem_range.2 (Finset.mem_range.1 hm))
  have h1 := hS nd hnd hne
  have h2 := angleSum_mono (φ := φ) (ℓ := ℓ) (S := S) (x := nd.1) (ps := nd.2.1) (Xs := nd.2.2) fun p hp => by
    have := hmax p.1 (Finset.mem_range.2 (hlt nd hnd p hp)); linarith
  exact absurd (h2.trans_lt h1) (by rw [show (nd.1, nd.2.1, nd.2.2) = nd from rfl, hℓ nd hnd]; exact lt_irrefl _)

/-- Leaving out nodes decreases the angle sum. -/
lemma angleSum_present (mask : ℕ) (nd : ℕ × List (ℕ × ℕ) × List ℕ) :
    angleSum φ ℓ (present mask nd) ≤ angleSum φ ℓ nd := by
  unfold angleSum present
  refine add_le_add ?_ le_rfl
  exact List.Sublist.sum_le_sum ((List.filter_sublist).map _) fun a ha => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha; exact arctan_nonneg.2 (exp_pos _).le

/-- **Lower bounds**, on the nodes that are not in `mask`. -/
lemma sub_principle {s : ℕ → ℝ} {mask : ℕ} (hN : nodes.map Prod.fst = List.range N)
    (hlt : ∀ nd ∈ nodes, ∀ p ∈ nd.2.1, p.1 < N)
    (hs : ∀ nd ∈ nodes, nd.1 ≠ v₀ → absent mask nd.1 = false → π < angleSum φ s (present mask nd))
    (hℓ : ∀ nd ∈ nodes, angleSum φ ℓ nd = π) (h₀ : s v₀ < ℓ v₀) :
    ∀ x < N, absent mask x = false → s x < ℓ x := by
  intro x hx hxm
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image ((Finset.range N).filter fun x => absent mask x = false)
    (fun x => ℓ x - s x) ⟨x, Finset.mem_filter.2 ⟨Finset.mem_range.2 hx, hxm⟩⟩
  obtain ⟨hmN, hmm⟩ := Finset.mem_filter.1 hm
  by_contra hcon
  have hmneg : ℓ m ≤ s m := by
    have := hmin x (Finset.mem_filter.2 ⟨Finset.mem_range.2 hx, hxm⟩); push Not at hcon; linarith
  have hne : m ≠ v₀ := by rintro rfl; exact absurd h₀ (not_lt.2 hmneg)
  obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 (hN ▸ List.mem_range.2 (Finset.mem_range.1 hmN))
  have h1 := hs nd hnd hne hmm
  have h2 : angleSum φ s (present mask nd) ≤ angleSum φ ℓ (present mask nd) :=
    angleSum_mono (x := nd.1) fun p hp => by
      obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
      have := hmin p.1 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt nd hnd p hp1), by simpa using hp2⟩)
      linarith
  have h3 := angleSum_present (φ := φ) (ℓ := ℓ) mask nd
  rw [hℓ nd hnd] at h3
  linarith

/-- The links between the nodes that are not in `mask`. -/
lemma links_ge {s : ℕ → ℝ} {mask : ℕ} : ∀ (l : List ℕ) (a : ℕ),
    (∀ x ∈ a :: l, absent mask x = false → s x ≤ ℓ x) →
      ((pairs mask (a :: l)).map fun p => exp (s p.1 + s p.2)).sum ≤ links ℓ a l
  | [], a, _ => by simp [pairs, links]
  | b :: l, a, h => by
    have ih := links_ge l b fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [pairs, links]
    rcases ha : absent mask a with _ | _
    · rcases hb : absent mask b with _ | _
      · simp only [Bool.or_false, Bool.cond_false, List.map_cons, List.sum_cons]
        have h1 := h a (by simp) ha
        have h2 := h b (by simp) hb
        exact add_le_add (exp_le_exp.2 (add_le_add h1 h2)) ih
      · simp only [Bool.or_true, Bool.cond_true]
        exact ih.trans (le_add_of_nonneg_left (exp_pos _).le)
    · simp only [Bool.true_or, Bool.cond_true]
      exact ih.trans (le_add_of_nonneg_left (exp_pos _).le)

end Malfatti.Cert
