import Modules.Euclidean.NormalForm
import Modules.Basic.Greedy
import Definitions.Melissen
import Mathlib.Algebra.BigOperators.Intervals

/-!
# From the normal form to the Euclidean statement

`euclideanMelissen_of_melissenConjecture`: the normal-form statement `MelissenConjecture n`
(about the `Triangle`/`Disc`/`Packing` model with unit incircle at the origin) implies the trusted
Euclidean statement `EuclideanMelissen n` (`Definitions.Euclidean`).

Proof: given a triangle `ABC` and discs in it, `exists_normalForm` gives the shape `T` and a
similarity `f` with ratio `1 / ρ`. Every disc of positive radius goes to a disc of radius `r / ρ`
inside the normalised triangle, and disjoint interiors become `Disc.NoOverlap`. A disc of radius `0`
is moved to the touching point `(1, 0)` of the incircle with side `0`: a point on the boundary is
never inside another disc. This gives a `Packing T n` of area `∑ (r i / ρ)²`, and the two greedy
values agree (`greedyValue_eq`).
-/

namespace Malfatti.Statement

open EuclideanGeometry Real

/-! ### The greedy value -/

lemma sum_Icc_pow_eq (t : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, t ^ (4 * j) = ∑ j : Fin k, (t ^ 4) ^ ((j : ℕ) + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (t ^ 4) ^ (j + 1))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih, ← pow_mul]

lemma chainValue_eq (T : Triangle) (m : Fin 3 → ℕ) : chainValue T.t m = chainArea T m := by
  simp only [chainValue, chainArea, sum_Icc_pow_eq]

/-- The allocation of `k` corner discs given by a count vector `m` with `∑ m = k`. -/
def allocationOf {k : ℕ} (m : Fin 3 → ℕ) (hm : ∑ X, m X + 1 = k + 1) : Allocation k :=
  ⟨fun i => ⟨m i, by
    have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega⟩, by simp only; omega⟩

lemma allocationOf_count {k : ℕ} (m : Fin 3 → ℕ) (hm : ∑ X, m X + 1 = k + 1) :
    (allocationOf m hm).count = m := rfl

/-- The greedy value of the statement is the `greedyArea` of the normal form. -/
theorem greedyValue_eq (T : Triangle) (n : ℕ) : greedyValue T.t n = greedyArea T n := by
  cases n with
  | zero =>
    have : IsEmpty {m : Fin 3 → ℕ // ∑ X, m X + 1 = 0} := ⟨fun m => by omega⟩
    rw [greedyValue, Real.iSup_of_isEmpty]
    rfl
  | succ k =>
    have hle : ∀ m : {m : Fin 3 → ℕ // ∑ X, m X + 1 = k + 1},
        chainValue T.t m ≤ greedyArea T (k + 1) := fun ⟨m, hm⟩ => by
      show chainValue T.t m ≤ _
      have := chainArea_le_greedyArea T (allocationOf m hm)
      rwa [allocationOf_count, ← chainValue_eq] at this
    have : Nonempty {m : Fin 3 → ℕ // ∑ X, m X + 1 = k + 1} :=
      ⟨⟨(Allocation.allInFirst k).count, (Allocation.allInFirst k).sum_count⟩⟩
    apply le_antisymm (ciSup_le hle)
    have hb : BddAbove (Set.range fun m : {m : Fin 3 → ℕ // ∑ X, m X + 1 = k + 1} =>
        chainValue T.t m) := ⟨greedyArea T (k + 1), by rintro _ ⟨m, rfl⟩; exact hle m⟩
    rw [greedyArea_succ, ← chainValue_eq]
    exact le_ciSup (f := fun m : {m : Fin 3 → ℕ // ∑ X, m X + 1 = k + 1} => chainValue T.t m) hb
      ⟨(bestAllocation T k).count, (bestAllocation T k).sum_count⟩

/-! ### Degenerate discs -/

/-- The disc of radius `0` at the touching point `(1, 0)` of the incircle and side `0`. -/
def touchPoint : Disc := ⟨1, 0, 0⟩

lemma touchPoint_inside (T : Triangle) : touchPoint.Inside T := by
  intro i
  have h1 := cos4_sq_add_sin4_sq (T.t 1)
  have h2 := cos4_sq_add_sin4_sq (T.t 2)
  fin_cases i <;> simp [touchPoint, Disc.centre, dot] <;> nlinarith [sq_nonneg (sin4 (T.t 1)),
    sq_nonneg (sin4 (T.t 2)), sq_nonneg (cos4 (T.t 1) - 1), sq_nonneg (cos4 (T.t 2) - 1)]

/-- A point on side `0` is never inside another disc of the triangle. -/
lemma touchPoint_noOverlap {T : Triangle} {E : Disc} (hE : E.Inside T) (hr : 0 ≤ E.r) :
    touchPoint.NoOverlap E := by
  have h := hE 0
  simp only [Triangle.normal_zero, dot, Disc.centre, one_mul, zero_mul, add_zero] at h
  simp only [Disc.NoOverlap, touchPoint, zero_add]
  nlinarith [sq_nonneg E.y]

/-! ### The bridge -/

/-- **The normal form implies the Euclidean statement.** -/
theorem euclideanMelissen_of_melissenConjecture {n : ℕ} (h : MelissenConjecture n) :
    EuclideanMelissen n := by
  intro A B C hABC c r hr hin hdisj
  obtain ⟨T, ρ, f, hρ, hinr, hT, hiso, hInside, -⟩ := exists_normalForm A B C hABC
  rw [hinr, ← hT, greedyValue_eq]
  -- the discs in normal form; discs of radius `0` go to the touching point
  let disc : Fin n → Disc := fun i =>
    if r i = 0 then touchPoint else ⟨(f (c i)).1, (f (c i)).2, r i / ρ⟩
  have hdr : ∀ i, (disc i).r = r i / ρ := by
    intro i; by_cases h0 : r i = 0 <;> simp [disc, h0, touchPoint]
  have hnn : ∀ i, 0 ≤ (disc i).r := fun i => by rw [hdr]; exact div_nonneg (hr i) hρ.le
  have hins : ∀ i, (disc i).Inside T := by
    intro i
    by_cases h0 : r i = 0
    · simp only [disc, h0, ↓reduceIte]; exact touchPoint_inside T
    · simp only [disc, h0, ↓reduceIte]; exact hInside (c i) (r i) (hr i) (hin i)
  have hno : Pairwise fun i j => (disc i).NoOverlap (disc j) := by
    intro i j hij
    by_cases hi : r i = 0
    · have e : disc i = touchPoint := by simp [disc, hi]
      rw [e]; exact touchPoint_noOverlap (hins j) (hnn j)
    by_cases hj : r j = 0
    · have e : disc j = touchPoint := by simp [disc, hj]
      rw [e]; exact (touchPoint_noOverlap (hins i) (hnn i)).symm
    have hri : 0 < r i := lt_of_le_of_ne (hr i) (Ne.symm hi)
    have hrj : 0 < r j := lt_of_le_of_ne (hr j) (Ne.symm hj)
    have hd := add_le_dist_of_disjoint hri hrj (hdisj hij)
    have hd2 : (r i + r j) ^ 2 ≤ dist (c i) (c j) ^ 2 := by
      have : 0 ≤ r i + r j := by linarith
      nlinarith
    rw [← hiso] at hd2
    simp only [Disc.NoOverlap, disc, hi, hj, ↓reduceIte]
    rw [← add_div, div_pow, div_le_iff₀ (by positivity)]
    linarith
  let P : Packing T n := ⟨disc, hnn, hins, hno⟩
  have harea : ∑ i, π * r i ^ 2 = π * ρ ^ 2 * P.area := by
    simp only [Packing.area, P, hdr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [harea]
  exact mul_le_mul_of_nonneg_left (h T P) (by positivity)

end Malfatti.Statement
