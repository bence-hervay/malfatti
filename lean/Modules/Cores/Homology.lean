import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Euler's inequality and exactness for a connected triangulated surface

A surface made of triangles is a finite set `D` of darts with a rotation `σ` of the darts of each face (`σ³ = 1`) and a map `α` that reverses darts (`α² = 1`). Its nodes
are given by a map `q` from the darts to a set `κ`, with `q (σ (α d)) = q d`: the next dart around the first node of `d`.

`card_le_and`: if the surface is connected, then
* `V - E + F ≤ 2`, that is `6 |κ| ≤ |D| + 12`;
* in the case of equality every flow is the difference of a function on the faces. This is the algebraic form of Jordan's theorem.

Both follow from one linear map: functions `h` on faces, `g` on nodes and `s` on edges are sent to the function `h(left) - h(right) + g(start) - g(end) + s` on darts. The three parts are
orthogonal, so by connectedness the only relations are the constants, one for `h` and one for `g`.
-/

namespace Malfatti

namespace Cores

namespace Homology

variable {D : Type*} [Fintype D]

/-- Classes with `m` elements each: their number is `|D| / m`. -/
lemma exists_classes (O : D → Finset D) (m : ℕ) (h1 : ∀ d, d ∈ O d) (h2 : ∀ d, ∀ e ∈ O d, O e = O d) (h3 : ∀ d, (O d).card = m) :
    ∃ f : D → Set.range O, Function.Surjective f ∧ (∀ d e, f e = f d ↔ e ∈ O d) ∧ Nat.card D = m * Nat.card (Set.range O) := by
  classical
  refine ⟨fun d => ⟨O d, d, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨_, d, rfl⟩; exact ⟨d, rfl⟩
  · intro d e
    exact ⟨fun h => by have h' : O e = O d := congrArg Subtype.val h; exact h' ▸ h1 e, fun h => Subtype.ext (h2 d e h)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := fun d => (⟨O d, d, rfl⟩ : Set.range O)) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      Finset.sum_const_nat (m := m), Finset.card_univ, mul_comm]
    rintro ⟨_, d, rfl⟩ -
    rw [← h3 d]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by have h' : O e = O d := congrArg Subtype.val h; exact h' ▸ h1 e, fun h => Subtype.ext (h2 d e h)⟩

/-- A closed connected surface made of triangles, as a set of darts. -/
structure Rotation (σ α : D → D) : Prop where
  rev : ∀ d, α (α d) = d
  rev_ne : ∀ d, α d ≠ d
  next : ∀ d, σ (σ (σ d)) = d
  next_ne : ∀ d, σ d ≠ d
  conn : ∀ S : Set D, S.Nonempty → (∀ d ∈ S, σ d ∈ S) → (∀ d ∈ S, α d ∈ S) → ∀ d, d ∈ S

variable {σ α : D → D} {κ : Type*} {q : D → κ}

/-- Gradients are orthogonal to boundaries of faces. -/
lemma orthogonal (R : Rotation σ α) (hq : ∀ d, q (σ (α d)) = q d) (h : D → ℚ) (hh : ∀ d, h (σ d) = h d) (g : κ → ℚ) :
    ∑ d, (g (q d) - g (q (α d))) * (h d - h (α d)) = 0 := by
  have hα : Function.Bijective α := (Function.Involutive.bijective R.rev)
  have hσ : Function.Bijective σ := by
    refine ⟨fun a b e => ?_, fun a => ⟨σ (σ a), R.next a⟩⟩
    rw [← R.next a, ← R.next b, e]
  have e1 : ∑ d, g (q (α d)) * h (α d) = ∑ d, g (q d) * h d := hα.sum_comp fun d => g (q d) * h d
  have e2 : ∑ d, g (q (α d)) * h d = ∑ d, g (q d) * h (α d) := by
    rw [← hα.sum_comp]; simp only [R.rev]
  have e3 : ∑ d, g (q d) * h (α d) = ∑ d, g (q d) * h d := by
    rw [← (hσ.comp hα).sum_comp (fun d => g (q d) * h d)]
    simp only [Function.comp, hq, hh]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, e1, e2, e3]; ring

/-- Euler's inequality, and exactness in the case of equality. The proof uses the linear map described above, together with two values that fix the constants. -/
theorem card_le_and [Fintype κ] (R : Rotation σ α) (d₀ : D) (hs : Function.Surjective q) (hq : ∀ d, q (σ (α d)) = q d) :
    6 * Fintype.card κ ≤ Fintype.card D + 12 ∧
    (Fintype.card D + 12 ≤ 6 * Fintype.card κ → ∀ c : D → ℚ, (∀ d, c (α d) = -c d) → (∀ g : κ → ℚ, ∑ d, g (q d) * c d = 0) →
      ∃ h : D → ℚ, (∀ d, h (σ d) = h d) ∧ ∀ d, c d = h d - h (α d)) := by
  classical
  obtain ⟨f, hf, hf', cardF⟩ := exists_classes (fun d => {d, σ d, σ (σ d)}) 3 (by simp)
    (by
      intro d e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rfl
      · ext x; simp only [R.next, Finset.mem_insert, Finset.mem_singleton]; tauto
      · ext x; simp only [R.next, Finset.mem_insert, Finset.mem_singleton]; tauto)
    (by
      intro d
      have h1 := R.next_ne d
      have h2 := R.next_ne (σ d)
      have h3 : σ (σ d) ≠ d := fun h => R.next_ne d (by have := R.next d; rwa [h] at this)
      rw [Finset.card_insert_of_notMem (by simp [h1.symm, h3.symm]), Finset.card_insert_of_notMem (by simp [h2.symm]), Finset.card_singleton])
  obtain ⟨e, he, he', cardE⟩ := exists_classes (fun d => {d, α d}) 2 (by simp)
    (by
      intro d e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · rfl
      · ext x; simp only [R.rev, Finset.mem_insert, Finset.mem_singleton]; tauto)
    (by
      intro d
      rw [Finset.card_insert_of_notMem (by simp [(R.rev_ne d).symm]), Finset.card_singleton])
  have hfσ : ∀ d, f (σ d) = f d := fun d => (hf' d _).2 (by simp)
  have heα : ∀ d, e (α d) = e d := fun d => (he' d _).2 (by simp)
  generalize Set.range (fun d => ({d, σ d, σ (σ d)} : Finset D)) = F at *
  generalize Set.range (fun d => ({d, α d} : Finset D)) = E at *
  have : Fintype F := Fintype.ofSurjective f hf
  have : Fintype E := Fintype.ofSurjective e he
  simp only [Nat.card_eq_fintype_card] at cardF cardE
  let Ψ : (F → ℚ) × (κ → ℚ) × (E → ℚ) →ₗ[ℚ] (D → ℚ) × ℚ × ℚ :=
    { toFun := fun x => (fun d => x.1 (f d) - x.1 (f (α d)) + (x.2.1 (q d) - x.2.1 (q (α d))) + x.2.2 (e d), x.1 (f d₀), x.2.1 (q d₀))
      map_add' := fun x y => by
        refine Prod.ext (funext fun d => ?_) rfl
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
      map_smul' := fun r x => by
        refine Prod.ext (funext fun d => ?_) rfl
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  -- the parts of the image are orthogonal
  have parts : ∀ (h : F → ℚ) (g : κ → ℚ) (c : D → ℚ), (∀ d, c d = h (f d) - h (f (α d)) + (g (q d) - g (q (α d)))) →
      (∀ g : κ → ℚ, ∑ d, g (q d) * c d = 0) → (∀ d, c (α d) = -c d) → ∀ d, g (q d) - g (q (α d)) = 0 := by
    intro h g c hc hflow hc'
    have hα : Function.Bijective α := (Function.Involutive.bijective R.rev)
    have o1 := orthogonal R hq (fun d => h (f d)) (fun d => by simp only [hfσ]) g
    have o2 : ∑ d, (g (q d) - g (q (α d))) * c d = 0 := by
      have : ∑ d, g (q (α d)) * c d = -∑ d, g (q d) * c d := by
        rw [← hα.sum_comp, ← Finset.sum_neg_distrib]; simp only [R.rev, hc', mul_neg]
      simp only [sub_mul, Finset.sum_sub_distrib, this, hflow, neg_zero, sub_zero]
    have o3 : ∑ d, (g (q d) - g (q (α d))) ^ 2 = 0 := by
      rw [← sub_eq_zero.2 (o2.trans o1.symm), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by rw [hc]; ring
    intro d
    exact pow_eq_zero_iff (two_ne_zero) |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun d _ => sq_nonneg _).1 o3 d (Finset.mem_univ d))
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨h, g, s⟩ hx
    have h1 : ∀ d, h (f d) - h (f (α d)) + (g (q d) - g (q (α d))) + s (e d) = 0 := fun d => congrFun (congrArg Prod.fst hx) d
    have h2 : h (f d₀) = 0 := congrArg (fun x => x.2.1) hx
    have h3 : g (q d₀) = 0 := congrArg (fun x => x.2.2) hx
    have hs0 : ∀ d, s (e d) = 0 := fun d => by
      have a := h1 d
      have b := h1 (α d)
      rw [R.rev, heα] at b
      linarith
    have hg : ∀ d, g (q d) - g (q (α d)) = 0 := by
      refine parts h g (fun _ => 0) (fun d => ?_) (by simp) (by simp)
      have := h1 d; rw [hs0 d] at this; linarith
    have hh : ∀ d, h (f d) - h (f (α d)) = 0 := fun d => by
      have a := h1 d; have b := hg d; have c := hs0 d; linarith
    have ch : ∀ d, h (f d) = 0 := R.conn {d | h (f d) = 0} ⟨d₀, h2⟩ (fun d hd => by simpa only [Set.mem_ofPred_eq, hfσ] using hd)
      (fun d hd => by have := hh d; simp only [Set.mem_ofPred_eq] at hd ⊢; linarith)
    have cg : ∀ d, g (q d) = 0 := by
      refine R.conn {d | g (q d) = 0} ⟨d₀, h3⟩ (fun d hd => ?_) (fun d hd => by have := hg d; simp only [Set.mem_ofPred_eq] at hd ⊢; linarith)
      have a := hg d
      have b := hq (α d)
      rw [R.rev] at b
      simp only [Set.mem_ofPred_eq] at hd ⊢
      rw [b]; linarith
    refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
    · obtain ⟨d, rfl⟩ := hf x; exact ch d
    · obtain ⟨d, rfl⟩ := hs x; exact cg d
    · obtain ⟨d, rfl⟩ := he x; exact hs0 d
  have d1 : Module.finrank ℚ ((F → ℚ) × (κ → ℚ) × (E → ℚ)) = Fintype.card F + (Fintype.card κ + Fintype.card E) := by
    simp [Module.finrank_prod]
  have d2 : Module.finrank ℚ ((D → ℚ) × ℚ × ℚ) = Fintype.card D + 2 := by
    simp [Module.finrank_prod]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [d1, d2] at hle
  refine ⟨by omega, fun heq c hc hflow => ?_⟩
  have hsurj : Function.Surjective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [d1, d2]; omega)).1 hinj
  obtain ⟨⟨h, g, s⟩, hx⟩ := hsurj (c, 0, 0)
  have h1 : ∀ d, h (f d) - h (f (α d)) + (g (q d) - g (q (α d))) + s (e d) = c d := fun d => congrFun (congrArg Prod.fst hx) d
  have hs0 : ∀ d, s (e d) = 0 := fun d => by
    have a := h1 d
    have b := h1 (α d)
    rw [R.rev, heα, hc] at b
    linarith
  have hg := parts h g c (fun d => by have := h1 d; rw [hs0 d] at this; linarith) hflow hc
  exact ⟨fun d => h (f d), fun d => by simp only [hfσ], fun d => by have a := h1 d; have b := hg d; have c := hs0 d; linarith⟩

end Homology

end Cores

end Malfatti
