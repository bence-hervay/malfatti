import Modules.Comparison.Basic
import Modules.Comparison.MalfattiGapCerts
import Modules.Comparison.Goldberg

/-!
# Type 4.041: the Malfatti circles plus a gap disc on a side are never optimal (four discs)

Contact type 4.041: the three Malfatti circles and the disc in the curvilinear gap between the Malfatti
circles of corners `i`, `i + 1` and their common side. By Ford's relation
`1/√r = 1/√rᵢ + 1/√r_{i+1}` and `√rⱼ = (1 + tⱼ)/√P` (`P = ∏ (1 + tₖ)`), its radius is rational in the shape:

  `gapRadius T i = (1 + tᵢ)² (1 + t_{i+1})² / (P (2 + tᵢ + t_{i+1})²)`.

**Theorem** (`malfattiGapArea_lt_greedyArea`). `malfattiGapArea T i < greedyArea T 4`. The smallest relative
margin is `7.67 %` (numerically, near the equilateral triangle).

Proof: the incircle plus one chain disc per corner already beats the arrangement, at every shape, and that
comparison value `1 + t₀⁴ + t₁⁴ + t₂⁴` is symmetric. So one Handelman certificate on the cube
`0 ≤ a, b, c ≤ 1` modulo the quadric (`MalfattiGapCerts`) covers every corner. No sorting and no case split.

What is *not* done here: deriving `gapRadius` from the contacts (Ford's relation) in Lean.
-/

namespace Malfatti

/-- Radius of the Ford gap disc between the Malfatti circles of corners `i`, `i + 1` on their common side. -/
noncomputable def gapRadius (T : Triangle) (i : Fin 3) : ℝ :=
  (1 + T.t i) ^ 2 * (1 + T.t (i + 1)) ^ 2
    / ((1 + T.t 0) * (1 + T.t 1) * (1 + T.t 2) * (2 + T.t i + T.t (i + 1)) ^ 2)

/-- Total area of type 4.041 (over `π`). -/
noncomputable def malfattiGapArea (T : Triangle) (i : Fin 3) : ℝ :=
  (malfattiPacking T).area + gapRadius T i ^ 2

namespace MalfattiGap

/-- The comparison in coordinates `(a, b, c) = (tᵢ, t_{i+1}, t_{i+2})`. -/
lemma area_lt {a b c : ℝ} (h : a * b + b * c + c * a = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) :
    ((1 + a) ^ 4 + (1 + b) ^ 4 + (1 + c) ^ 4) / ((1 + a) * (1 + b) * (1 + c)) ^ 2
      + ((1 + a) ^ 2 * (1 + b) ^ 2 / ((1 + a) * (1 + b) * (1 + c) * (2 + a + b) ^ 2)) ^ 2
      < 1 + a ^ 4 + b ^ 4 + c ^ 4 := by
  have key := gap_pos h ha hb hc (by linarith) (by linarith) (by linarith)
  have hP : 0 < (1 + a) * (1 + b) * (1 + c) := by positivity
  have hW : 0 < 2 + a + b := by positivity
  have e : ((1 + a) ^ 4 + (1 + b) ^ 4 + (1 + c) ^ 4) / ((1 + a) * (1 + b) * (1 + c)) ^ 2
      + ((1 + a) ^ 2 * (1 + b) ^ 2 / ((1 + a) * (1 + b) * (1 + c) * (2 + a + b) ^ 2)) ^ 2
      = (((1 + a) ^ 4 + (1 + b) ^ 4 + (1 + c) ^ 4) * (2 + a + b) ^ 4 + (1 + a) ^ 4 * (1 + b) ^ 4)
        / (((1 + a) * (1 + b) * (1 + c)) ^ 2 * (2 + a + b) ^ 4) := by
    field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

end MalfattiGap

/-- **Type 4.041 is never optimal**: the Malfatti circles plus the gap disc on any side have less area than
the best chain packing of four discs (`greedyArea T 4`). -/
theorem malfattiGapArea_lt_greedyArea (T : Triangle) (i : Fin 3) : malfattiGapArea T i < greedyArea T 4 := by
  have h0 := T.pos i; have h1 := T.pos (i + 1); have h2 := T.pos (i + 2)
  have key := MalfattiGap.area_lt (T.angle_sum_rotate i) h0.le h1.le h2.le (T.lt_one i).le
    (T.lt_one (i + 1)).le (T.lt_one (i + 2)).le
  -- the comparison value is the chain area of one disc per corner
  have hg : 1 + T.t i ^ 4 + T.t (i + 1) ^ 4 + T.t (i + 2) ^ 4 ≤ greedyArea T 4 := by
    have := (greedyArea_four_ge T (Equiv.refl _)).1
    simp only [Equiv.refl_apply] at this
    fin_cases i <;> simp at this ⊢ <;> linarith
  -- rewrite the area in rotated coordinates
  have hP : (1 + T.t 0) * (1 + T.t 1) * (1 + T.t 2) = (1 + T.t i) * (1 + T.t (i + 1)) * (1 + T.t (i + 2)) := by
    fin_cases i <;> simp <;> ring
  have hA : malfattiGapArea T i
      = ((1 + T.t i) ^ 4 + (1 + T.t (i + 1)) ^ 4 + (1 + T.t (i + 2)) ^ 4)
          / ((1 + T.t i) * (1 + T.t (i + 1)) * (1 + T.t (i + 2))) ^ 2
        + ((1 + T.t i) ^ 2 * (1 + T.t (i + 1)) ^ 2
          / ((1 + T.t i) * (1 + T.t (i + 1)) * (1 + T.t (i + 2)) * (2 + T.t i + T.t (i + 1)) ^ 2)) ^ 2 := by
    rw [malfattiGapArea, malfattiPacking_area_rotate T i, gapRadius, hP]
    congr 1
    unfold malfattiArea malfattiRadiusOf
    have := T.pos 0; have := T.pos 1; have := T.pos 2
    fin_cases i <;> simp <;> field_simp <;> ring
  rw [hA]
  linarith

end Malfatti
