import Modules.Comparison.Basic
import Modules.Comparison.MalfattiIntersticeCerts
import Modules.Comparison.Goldberg
import Mathlib.Analysis.Real.Sqrt

/-!
# Type 4.043: the Malfatti circles plus the interstice disc are never optimal (four discs)

Contact type 4.043: the three Malfatti circles and the disc in their curvilinear interstice, touching
all three. With `kᵢ = 1/rᵢ = P/(1 + tᵢ)²` (`P = ∏ (1 + tⱼ)`) Descartes' theorem gives the curvature
`k₄ = k₀ + k₁ + k₂ + 2 √(k₀k₁ + k₁k₂ + k₂k₀)`, and `k₀k₁ + k₁k₂ + k₂k₀ = S := ∑ (1 + tⱼ)²`:

  `intersticeRadius T = 1 / (P ∑ 1/(1 + tⱼ)² + 2 √S)`.

**Theorem** (`malfattiIntersticeArea_lt_greedyArea`). `malfattiIntersticeArea T < greedyArea T 4`; the smallest
relative margin is `8.85 %`, at the equilateral triangle (numerically).

Proof. The radius decreases in `√S`, and `√S ≥ L := 0.577 (3 + ∑ tⱼ)` (Cauchy–Schwarz, `0.577² < 1/3`), so
`r₄ ≤ P / (E + 2 L P)` with `E = ∑ᵢ ∏_{j ≠ i} (1 + tⱼ)²`. The arrangement and the comparison value
`1 + ∑ tⱼ⁴` (one chain disc per corner) are symmetric, so the corners may be sorted, and the remaining
polynomial inequality (degree 18) has a Handelman certificate modulo the quadric (`MalfattiIntersticeCerts`).

What is *not* done here: deriving `intersticeRadius` from the contacts (Descartes' theorem) in Lean.
-/

namespace Malfatti

/-- Radius of the disc in the interstice of the three Malfatti circles (Descartes). -/
noncomputable def intersticeRadius (T : Triangle) : ℝ :=
  1 / ((∏ j, (1 + T.t j)) * ∑ j, 1 / (1 + T.t j) ^ 2 + 2 * Real.sqrt (∑ j, (1 + T.t j) ^ 2))

/-- Total area of type 4.043 (over `π`). -/
noncomputable def malfattiIntersticeArea (T : Triangle) : ℝ :=
  (malfattiPacking T).area + intersticeRadius T ^ 2

namespace MalfattiInterstice

/-- The comparison in sorted coordinates, with `√S` replaced by its lower bound `L`. -/
lemma sorted_lt {a b c : ℝ} (h : a * b + b * c + c * a = 1) (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (ha1 : a ≤ 1) :
    ((1 + a) ^ 4 + (1 + b) ^ 4 + (1 + c) ^ 4) / ((1 + a) * (1 + b) * (1 + c)) ^ 2
      + ((1 + a) * (1 + b) * (1 + c) / ((1 + b) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + c) ^ 2
        + (1 + a) ^ 2 * (1 + b) ^ 2
        + 2 * (577 / 1000 * (3 + a + b + c)) * ((1 + a) * (1 + b) * (1 + c)))) ^ 2
      < 1 + a ^ 4 + b ^ 4 + c ^ 4 := by
  have hb0 : 0 ≤ b := hc.trans hcb
  have ha0 : 0 ≤ a := hb0.trans hba
  have key := interstice_pos h (by linarith) (by linarith) (by linarith) hc ha0 hb0
  have hP : 0 < (1 + a) * (1 + b) * (1 + c) := by positivity
  have hK : 0 < (1 + b) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + b) ^ 2
        + 2 * (577 / 1000 * (3 + a + b + c)) * ((1 + a) * (1 + b) * (1 + c)) := by positivity
  -- only four quantities matter: `K`, `P`, `M = ∑ (1 + t)⁴` and `G = 1 + ∑ t⁴`
  generalize (1 + b) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + b) ^ 2
        + 2 * (577 / 1000 * (3 + a + b + c)) * ((1 + a) * (1 + b) * (1 + c)) = K at key hK ⊢
  generalize (1 + a) * (1 + b) * (1 + c) = P at key hP ⊢
  generalize (1 + a) ^ 4 + (1 + b) ^ 4 + (1 + c) ^ 4 = M at key ⊢
  generalize 1 + a ^ 4 + b ^ 4 + c ^ 4 = G at key ⊢
  have e : M / P ^ 2 + (P / K) ^ 2 = (M * K ^ 2 + P ^ 4) / (P ^ 2 * K ^ 2) := by
    field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  have e2 : G * (P ^ 2 * K ^ 2) - (M * K ^ 2 + P ^ 4) = G * P ^ 2 * K ^ 2 - M * K ^ 2 - P ^ 4 := by ring
  linarith

end MalfattiInterstice

/-- **Type 4.043 is never optimal**: the Malfatti circles plus the interstice disc have less area than the
best chain packing of four discs (`greedyArea T 4`). -/
theorem malfattiIntersticeArea_lt_greedyArea (T : Triangle) : malfattiIntersticeArea T < greedyArea T 4 := by
  set σ := T.sortPerm
  obtain ⟨h01, h12⟩ := T.sortPerm_le
  set a := T.t (σ 2)
  set b := T.t (σ 1)
  set c := T.t (σ 0)
  have ha := T.pos (σ 2); have hb := T.pos (σ 1); have hc := T.pos (σ 0)
  have hs : ∀ f : ℝ → ℝ, ∑ j, f (T.t j) = f a + f b + f c := fun f => by
    rw [← Equiv.sum_comp σ (fun j => f (T.t j)), Fin.sum_univ_three]; simp only [a, b, c]; ring
  have hp : ∏ j, (1 + T.t j) = (1 + a) * (1 + b) * (1 + c) := by
    rw [← Equiv.prod_comp σ (fun j => 1 + T.t j), Fin.prod_univ_three]; simp only [a, b, c]; ring
  have hq : a * b + b * c + c * a = 1 := T.angle_sum_perm σ
  -- the area in sorted coordinates, with `s = √S`
  set s := Real.sqrt ((1 + a) ^ 2 + (1 + b) ^ 2 + (1 + c) ^ 2) with hs_def
  have hM : (malfattiPacking T).area
      = ((1 + a) ^ 4 + (1 + b) ^ 4 + (1 + c) ^ 4) / ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
    rw [malfattiPacking_area]
    have e := hs (fun x => (1 + x) ^ 4)
    simp only [Fin.sum_univ_three] at e
    have e2 := hp
    simp only [Fin.prod_univ_three] at e2
    have := T.pos 0; have := T.pos 1; have := T.pos 2
    unfold malfattiArea malfattiRadiusOf
    rw [← e2, ← e]
    field_simp
    try ring
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hP : 0 < (1 + a) * (1 + b) * (1 + c) := by positivity
  have hR : intersticeRadius T = (1 + a) * (1 + b) * (1 + c)
      / ((1 + b) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + b) ^ 2
        + 2 * s * ((1 + a) * (1 + b) * (1 + c))) := by
    have s1 : ∑ j, 1 / (1 + T.t j) ^ 2 = 1 / (1 + a) ^ 2 + 1 / (1 + b) ^ 2 + 1 / (1 + c) ^ 2 :=
      hs (fun x => 1 / (1 + x) ^ 2)
    have s2 : ∑ j, (1 + T.t j) ^ 2 = (1 + a) ^ 2 + (1 + b) ^ 2 + (1 + c) ^ 2 := hs (fun x => (1 + x) ^ 2)
    rw [intersticeRadius, hp, s1, s2, ← hs_def]
    have h1a : 1 + a ≠ 0 := by positivity
    have h1b : 1 + b ≠ 0 := by positivity
    have h1c : 1 + c ≠ 0 := by positivity
    have hE : (1 + a) * (1 + b) * (1 + c) * (1 / (1 + a) ^ 2 + 1 / (1 + b) ^ 2 + 1 / (1 + c) ^ 2)
        = ((1 + b) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + b) ^ 2)
          / ((1 + a) * (1 + b) * (1 + c)) := by
      rw [eq_div_iff hP.ne']
      field_simp [h1a, h1b, h1c]
    rw [hE, div_add' _ _ _ hP.ne', one_div_div]
  -- `√S ≥ L`
  have hL : 577 / 1000 * (3 + a + b + c) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hbound : intersticeRadius T ≤ (1 + a) * (1 + b) * (1 + c)
      / ((1 + b) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + c) ^ 2 + (1 + a) ^ 2 * (1 + b) ^ 2
        + 2 * (577 / 1000 * (3 + a + b + c)) * ((1 + a) * (1 + b) * (1 + c))) := by
    rw [hR]
    apply div_le_div_of_nonneg_left hP.le (by positivity)
    have := mul_le_mul_of_nonneg_right hL hP.le
    linarith
  have hR0 : 0 ≤ intersticeRadius T := by rw [hR]; positivity
  have key := MalfattiInterstice.sorted_lt hq hc.le h01 h12 (T.lt_one _).le
  have hg : 1 + a ^ 4 + b ^ 4 + c ^ 4 ≤ greedyArea T 4 := (greedyArea_four_ge T σ).1
  have hsq := pow_le_pow_left₀ hR0 hbound 2
  rw [malfattiIntersticeArea, hM]
  linarith

end Malfatti
