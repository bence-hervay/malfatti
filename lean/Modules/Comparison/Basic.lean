import Modules.Basic.Greedy
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Comparison engine: greedy candidates in sorted coordinates

Comparison certificates are polynomial inequalities in *sorted* shape coordinates `a ≥ b ≥ c`
(`a` = the sharpest corner). This file supplies the bridge between such statements and
`greedyArea T 4` for an arbitrary `T : Triangle`:

* `Triangle.sortPerm T` sorts the corners: `T.t (σ 0) ≤ T.t (σ 1) ≤ T.t (σ 2)` (`sortPerm_le`);
* `Allocation.perm σ m` moves an allocation along a permutation, and `chainArea_perm` reads its area in
  the permuted coordinates;
* `greedyArea_four_ge` gives the three candidate values for four discs, in sorted coordinates
  `(a, b, c) = (T.t (σ 2), T.t (σ 1), T.t (σ 0))`:
  `1 + a⁴ + b⁴ + c⁴` (one disc per corner), `1 + a⁴ + a⁸ + b⁴` (two in `a`, one in `b`) and
  `1 + a⁴ + a⁸ + a¹²` (three in `a`). Each is a chain packing, hence at most `greedyArea T 4`.
-/

namespace Malfatti

open Finset

/-- `∑_{j < n} x^(4 (j+1))`: area of the first `n` chain discs in a corner with coordinate `x`. -/
noncomputable def chainSum (x : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, (x ^ 4) ^ (j + 1)

lemma chainSum_zero (x : ℝ) : chainSum x 0 = 0 := by simp [chainSum]
lemma chainSum_one (x : ℝ) : chainSum x 1 = x ^ 4 := by simp [chainSum]
lemma chainSum_two (x : ℝ) : chainSum x 2 = x ^ 4 + x ^ 8 := by
  simp [chainSum, Finset.sum_range_succ]; ring
lemma chainSum_three (x : ℝ) : chainSum x 3 = x ^ 4 + x ^ 8 + x ^ 12 := by
  simp [chainSum, Finset.sum_range_succ]; ring

lemma chainArea_eq_chainSum (T : Triangle) (m : Fin 3 → ℕ) :
    chainArea T m = 1 + ∑ i, chainSum (T.t i) (m i) := by
  simp only [chainArea, chainSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun j => (T.t i ^ 4) ^ (j + 1)) (m i)

namespace Allocation

/-- Move an allocation along a permutation of the corners: corner `σ k` receives what `k` had. -/
def perm {k : ℕ} (σ : Equiv.Perm (Fin 3)) (m : Allocation k) : Allocation k :=
  ⟨m.1 ∘ σ.symm, (Equiv.sum_comp σ.symm (fun i => (m.1 i : ℕ))).trans m.2⟩

lemma count_perm {k : ℕ} (σ : Equiv.Perm (Fin 3)) (m : Allocation k) (i : Fin 3) :
    (m.perm σ).count i = m.count (σ.symm i) := rfl

/-- Allocation of three corner discs given by its three counts. -/
def mk3 (p q r : Fin 4) (h : (p : ℕ) + q + r = 3) : Allocation 3 :=
  ⟨![p, q, r], by simpa [Fin.sum_univ_three] using h⟩

end Allocation

/-- The chain area of a permuted allocation, read in the permuted coordinates. -/
lemma chainArea_perm (T : Triangle) {k : ℕ} (σ : Equiv.Perm (Fin 3)) (m : Allocation k) :
    chainArea T (m.perm σ).count = 1 + ∑ i, chainSum (T.t (σ i)) (m.count i) := by
  rw [chainArea_eq_chainSum]
  congr 1
  simp only [Allocation.count_perm]
  exact (Equiv.sum_comp σ (fun i => chainSum (T.t i) (m.count (σ.symm i)))).symm.trans
    (by simp)

namespace Triangle

/-- A permutation sorting the corners by increasing `t` (decreasing angle). -/
noncomputable def sortPerm (T : Triangle) : Equiv.Perm (Fin 3) := Tuple.sort T.t

lemma sortPerm_le (T : Triangle) :
    T.t (T.sortPerm 0) ≤ T.t (T.sortPerm 1) ∧ T.t (T.sortPerm 1) ≤ T.t (T.sortPerm 2) := by
  have h := Tuple.monotone_sort T.t
  exact ⟨h (by decide : (0 : Fin 3) ≤ 1), h (by decide : (1 : Fin 3) ≤ 2)⟩

/-- The angle-sum relation is symmetric, so it holds in any order of the corners. -/
lemma angle_sum_perm (T : Triangle) (σ : Equiv.Perm (Fin 3)) :
    T.t (σ 2) * T.t (σ 1) + T.t (σ 1) * T.t (σ 0) + T.t (σ 0) * T.t (σ 2) = 1 := by
  have h := T.angle_sum
  have hs : ∀ f : Fin 3 → ℝ, f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := fun f => by
    have := Equiv.sum_comp σ f
    simpa [Fin.sum_univ_three] using this
  -- `t₀t₁ + t₁t₂ + t₂t₀ = ((∑ t)² - ∑ t²) / 2` is symmetric
  have h1 := hs T.t
  have h2 : T.t (σ 0) ^ 2 + T.t (σ 1) ^ 2 + T.t (σ 2) ^ 2 = T.t 0 ^ 2 + T.t 1 ^ 2 + T.t 2 ^ 2 :=
    hs fun i => T.t i ^ 2
  have e1 : (T.t (σ 0) + T.t (σ 1) + T.t (σ 2)) ^ 2 = (T.t 0 + T.t 1 + T.t 2) ^ 2 := by rw [h1]
  linear_combination e1 / 2 - h2 / 2 + h

end Triangle

/-- **The three greedy candidates for four discs**, in sorted coordinates `a ≥ b ≥ c`
(`a = t (σ 2)`, `b = t (σ 1)`, `c = t (σ 0)` for any permutation `σ`). -/
lemma greedyArea_four_ge (T : Triangle) (σ : Equiv.Perm (Fin 3)) :
    1 + T.t (σ 2) ^ 4 + T.t (σ 1) ^ 4 + T.t (σ 0) ^ 4 ≤ greedyArea T 4 ∧
    1 + T.t (σ 2) ^ 4 + T.t (σ 2) ^ 8 + T.t (σ 1) ^ 4 ≤ greedyArea T 4 ∧
    1 + T.t (σ 2) ^ 4 + T.t (σ 2) ^ 8 + T.t (σ 2) ^ 12 ≤ greedyArea T 4 := by
  have key : ∀ (p q r : Fin 4) (h : (p : ℕ) + q + r = 3),
      1 + chainSum (T.t (σ 0)) p + chainSum (T.t (σ 1)) q + chainSum (T.t (σ 2)) r
        ≤ greedyArea T 4 := fun p q r h => by
    have := chainArea_le_greedyArea T ((Allocation.mk3 p q r h).perm σ)
    rw [chainArea_perm, Fin.sum_univ_three] at this
    simpa [Allocation.count, Allocation.mk3, add_assoc] using this
  refine ⟨?_, ?_, ?_⟩
  · have := key 1 1 1 rfl
    simp only [Fin.val_one, chainSum_one] at this
    linarith
  · have := key 0 1 2 rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, chainSum_zero, chainSum_one,
      chainSum_two] at this
    linarith
  · have := key 0 0 3 rfl
    simp only [Fin.val_zero, chainSum_zero] at this
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [h3, chainSum_three] at this
    linarith

end Malfatti
