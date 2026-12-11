import Definitions.Disc
import Modules.Basic.Triangle

/-!
# Discs and packings: basic facts

`Definitions.Disc` defines discs, `Disc.NoOverlap`, `Disc.Inside`, `Packing T n` and `Packing.area`.
This file proves that non-overlap is symmetric, that discs on opposite sides of a line do not overlap
(`Disc.noOverlap_of_separated`), and builds packings from discs indexed by any finite type
(`Packing.ofEquiv`).
-/

namespace Malfatti

namespace Disc

lemma NoOverlap.symm {D E : Disc} (h : D.NoOverlap E) : E.NoOverlap D := by
  unfold NoOverlap at *; nlinarith [h]

/-- Discs on opposite sides of a line do not overlap. The line is `⟪n, p⟫ = h` with `n` a unit vector, and
each disc is at least its radius away from it. -/
lemma noOverlap_of_separated {D E : Disc} (n : ℝ × ℝ) (hn : dot n n = 1) (h : ℝ)
    (hD : D.r ≤ dot n D.centre - h) (hE : E.r ≤ h - dot n E.centre)
    (hDr : 0 ≤ D.r) (hEr : 0 ≤ E.r) : D.NoOverlap E := by
  unfold NoOverlap
  simp only [dot, centre] at *
  have hs : 0 ≤ D.r + E.r := by linarith
  have hgap : D.r + E.r ≤ n.1 * (D.x - E.x) + n.2 * (D.y - E.y) := by linarith
  -- Cauchy–Schwarz for a unit vector, as a sum of squares
  have cs : (n.1 * (D.x - E.x) + n.2 * (D.y - E.y)) ^ 2 + (n.1 * (D.y - E.y) - n.2 * (D.x - E.x)) ^ 2
      = (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2 := by
    linear_combination ((D.x - E.x) ^ 2 + (D.y - E.y) ^ 2) * hn
  nlinarith [sq_nonneg (n.1 * (D.y - E.y) - n.2 * (D.x - E.x)), mul_le_mul hgap hgap hs (by linarith)]

end Disc

namespace Packing

variable {T : Triangle} {n : ℕ}

/-- A packing built from discs indexed by any type `ι` with `n` elements (via an enumeration `e`). -/
def ofEquiv {ι : Type*} (e : ι ≃ Fin n) (f : ι → Disc) (hr : ∀ i, 0 ≤ (f i).r)
    (hin : ∀ i, (f i).Inside T) (hno : Pairwise fun i j => (f i).NoOverlap (f j)) : Packing T n where
  disc := f ∘ e.symm
  radius_nonneg _ := hr _
  inside _ := hin _
  noOverlap _ _ hkl := hno (e.symm.injective.ne hkl)

lemma area_ofEquiv {ι : Type*} [Fintype ι] (e : ι ≃ Fin n) (f : ι → Disc) (hr : ∀ i, 0 ≤ (f i).r)
    (hin : ∀ i, (f i).Inside T) (hno : Pairwise fun i j => (f i).NoOverlap (f j)) :
    (ofEquiv e f hr hin hno).area = ∑ i, (f i).r ^ 2 :=
  Equiv.sum_comp e.symm (fun i => (f i).r ^ 2)

end Packing

end Malfatti
