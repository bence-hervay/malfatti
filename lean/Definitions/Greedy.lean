import Definitions.Triangle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Chain packings and the greedy area (up to four discs)

Corner `i` of the normalised triangle lies between sides `i + 1` and `i + 2`. The **chain** in corner `i`
is the sequence of discs inscribed in that corner (tangent to both sides) with radii `t_i ^ (2j)`,
`j = 0, 1, 2, …`; disc `0` is the incircle, and consecutive discs touch. The chain packing with
allocation `m` keeps the incircle and the first `m i` further discs of every corner `i`. Its area is

  `chainArea T m = 1 + ∑ᵢ ∑_{j=1}^{m i} t_i ^ (4j)`.

`greedyArea T n` is the largest chain area with `n - 1` corner discs (and `0` for `n = 0`).

**Relation to the greedy packing.** The greedy algorithm places the incircle first; every later disc is the
largest one that still fits. Up to four discs it takes only corner-chain discs, so for `n ≤ 4` its area is
`greedyArea T n`. In Lean this is `Statement.greedy_area` (`Results.Greedy`), a consequence of the general
method. There is also a short argument on paper: the only other candidates among the first four discs are gap discs next to a chain disc,
and a gap disc is larger than every chain disc still available only for shapes that violate
`t₀ t₁ + t₁ t₂ + t₂ t₀ = 1` (with `s = 1 / t`: the gap disc next to the first chain disc of `X`, of radius
`t_X² / (1 + t_X)²`, beats the second chain disc of `X` only if `s_X` exceeds the golden ratio, and the
first chain disc of another corner `Y` only if `s_Y > 1 + s_X`). `scripts/sweep_greedy.py`, at the root of
the repository, checks it numerically. From the fifth disc on the gap disc does win for some shapes; for
`n ≥ 5` `greedyArea` is not the area of the greedy packing, and it is not used there.

That chain packings are packings, and that `chainArea` is their area, is proved in
`Modules.Basic.Chain` (`chainPacking`, `chainPacking_area`).
-/

namespace Malfatti

/-- Area (over `π`) of the chain packing with allocation `m`: `1 + ∑ᵢ ∑_{j=1}^{m i} t_i ^ (4 j)`. -/
noncomputable def chainArea (T : Triangle) (m : Fin 3 → ℕ) : ℝ :=
  1 + ∑ i, ∑ j : Fin (m i), (T.t i ^ 4) ^ ((j : ℕ) + 1)

/-- An allocation of `k` corner discs to the three corners: `m i` discs go into the chain of
corner `i`. -/
abbrev Allocation (k : ℕ) := {m : Fin 3 → Fin (k + 1) // ∑ i, (m i : ℕ) = k}

namespace Allocation

/-- All `k` corner discs in corner `0`. -/
def allInFirst (k : ℕ) : Allocation k :=
  ⟨fun i => if i = 0 then Fin.last k else 0, by simp [Fin.sum_univ_three]⟩

/-- There is an allocation (needed for the maximum in `greedyArea`). -/
instance (k : ℕ) : Nonempty (Allocation k) := ⟨allInFirst k⟩

/-- The number of discs in each corner, as natural numbers. -/
def count {k : ℕ} (m : Allocation k) : Fin 3 → ℕ := fun i => m.1 i

end Allocation

/-- Area (over `π`, inradius `1`) of the best chain packing with `n - 1` corner discs. For `n ≤ 4` this is
the area of the greedy packing (`Statement.greedy_area`). -/
noncomputable def greedyArea (T : Triangle) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Finset.univ.sup' Finset.univ_nonempty fun m : Allocation k => chainArea T m.count

end Malfatti
