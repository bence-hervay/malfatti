import Modules.Comparison.Basic
import Modules.Comparison.MalfattiChainCerts
import Modules.Comparison.MalfattiUnique

/-!
# Type 4.040: the Malfatti circles plus a chain disc are never optimal (four discs)

The rigid four-disc arrangement 4.040 (contact type, see `Modules`) consists of the three
Malfatti circles and one more disc in a corner `i`, tangent to the two sides at `i` and to the Malfatti
circle of that corner. It is the next disc of the corner chain, of radius `tᵢ² rᵢ`. Its area is

  `malfattiChainArea T i = r₀² + r₁² + r₂² + tᵢ⁴ rᵢ²`,   `rᵢ = (1 + tᵢ) / ((1 + t_{i+1})(1 + t_{i+2}))`.

**Theorem** (`malfattiChainArea_lt_greedyArea`). `malfattiChainArea T i < greedyArea T 4` for every
triangle and every corner. Numerically the smallest relative margin is `1.05 %`, at angles
`(37.5°, 71.3°, 71.3°)` with the chain disc in the sharpest corner: a point where two greedy allocations tie.
This is the tightest explicit comparison among the four-disc contact types.

**Configuration form** (`malfattiChain_config_lt_greedyArea`): any three pairwise touching corner discs plus a
disc touching one of them from its corner side have less area than greedy; the radii are forced by
`Modules.Comparison.MalfattiUnique`.

## Proof

1. Sort the corners, `a ≥ b ≥ c` (`Triangle.sortPerm`). With `P = (1+a)(1+b)(1+c)`,
   `area · P² = (1+a)⁴ + (1+b)⁴ + (1+c)⁴ + x⁴ (1+x)⁴` for the chain corner `x ∈ {a, b, c}` (`area_mul_sq`).
2. Compare with one chain allocation on each piece of a split of `1 ≥ a ≥ b ≥ c ≥ 0`:
   * chain disc at `c` (largest angle): one disc per corner, everywhere;
   * chain disc at `a` or `b`: one per corner where `c ≥ a²`, two at `a` and one at `b` where `c ≤ a²`.
     (`c = a²` is the greedy tie curve between these two allocations; in the greedy region `b ≤ a³` of
     three discs at `a` the allocation `2 + 1 + 0` still wins against this arrangement, so no third piece.)
   Each comparison is a polynomial inequality with a Handelman certificate modulo the quadric
   (`MalfattiChainCerts`), checked by `linear_combination` and `positivity`.
3. Each allocation is a chain packing, hence at most `greedyArea T 4` (`greedyArea_four_ge`).
-/

namespace Malfatti

namespace MalfattiChain

/-- `area · P²`, in coordinates: `(1+a)⁴ + (1+b)⁴ + (1+c)⁴ + x⁴ (1+x)⁴`. -/
def num (a b c x : ℝ) : ℝ := (1 + a) ^ 4 + (1 + b) ^ 4 + (1 + c) ^ 4 + x ^ 4 * (1 + x) ^ 4

/-- The best of the three greedy candidates for four discs, in sorted coordinates `a ≥ b ≥ c`. -/
def best (a b c : ℝ) : ℝ :=
  max (1 + a ^ 4 + b ^ 4 + c ^ 4) (max (1 + a ^ 4 + a ^ 8 + b ^ 4) (1 + a ^ 4 + a ^ 8 + a ^ 12))

/-- **The comparison in sorted coordinates.** -/
theorem num_lt {a b c x : ℝ} (h : a * b + b * c + c * a = 1) (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (ha1 : a ≤ 1) (hx : x = a ∨ x = b ∨ x = c) :
    num a b c x < best a b c * ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
  have hb0 : 0 ≤ b := hc.trans hcb
  have ha0 : 0 ≤ a := hb0.trans hba
  have g0 : 0 ≤ 1 - a := by linarith
  have g1 : 0 ≤ a - b := by linarith
  have g2 : 0 ≤ b - c := by linarith
  have hP : 0 ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by positivity
  have b1 : (1 + a ^ 4 + b ^ 4 + c ^ 4) * ((1 + a) * (1 + b) * (1 + c)) ^ 2
      ≤ best a b c * ((1 + a) * (1 + b) * (1 + c)) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hP
  have b2 : (1 + a ^ 4 + a ^ 8 + b ^ 4) * ((1 + a) * (1 + b) * (1 + c)) ^ 2
      ≤ best a b c * ((1 + a) * (1 + b) * (1 + c)) ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hP
  unfold num
  -- two pieces: `c ≥ a²` (one chain disc per corner) and `c ≤ a²` (two at `a`, one at `b`)
  have hR1 : 0 ≤ c - a ^ 2 ∨ 0 ≤ a ^ 2 - c := by
    rcases le_total (a ^ 2) c with hR | hR
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hx with rfl | rfl | rfl
  · rcases hR1 with hR | hR
    · have := a_111_pos h g0 g1 g2 hc ha0 hb0 hR; linarith
    · have := a_210_pos h g0 g1 g2 hc ha0 hb0 hR; linarith
  · rcases hR1 with hR | hR
    · have := b_111_pos h g0 g1 g2 hc ha0 hb0 hR; linarith
    · have := b_210_pos h g0 g1 g2 hc ha0 hb0 hR; linarith
  · have := c_111_pos h g0 g1 g2 hc ha0 hb0; linarith

end MalfattiChain

/-! ### The arrangement in a triangle -/

/-- Total area of type 4.040: the Malfatti circles plus the chain disc (radius `tᵢ² rᵢ`) behind the
Malfatti circle of corner `i`. -/
noncomputable def malfattiChainArea (T : Triangle) (i : Fin 3) : ℝ :=
  (malfattiPacking T).area + (T.t i ^ 2 * T.malfattiRadius i) ^ 2

namespace MalfattiChain

lemma area_mul_sq (T : Triangle) (i : Fin 3) :
    malfattiChainArea T i * ((1 + T.t 0) * (1 + T.t 1) * (1 + T.t 2)) ^ 2
      = (1 + T.t 0) ^ 4 + (1 + T.t 1) ^ 4 + (1 + T.t 2) ^ 4 + T.t i ^ 4 * (1 + T.t i) ^ 4 := by
  have h0 := T.pos 0; have h1 := T.pos 1; have h2 := T.pos 2
  rw [malfattiChainArea, malfattiPacking_area]
  simp only [Triangle.malfattiRadius, malfattiArea, malfattiRadiusOf]
  fin_cases i <;> simp <;> field_simp

end MalfattiChain

/-- **Type 4.040 is never optimal**: the Malfatti circles plus a chain disc in any corner have less area
than the best chain packing of four discs (`greedyArea T 4`). -/
theorem malfattiChainArea_lt_greedyArea (T : Triangle) (i : Fin 3) :
    malfattiChainArea T i < greedyArea T 4 := by
  set σ := T.sortPerm
  obtain ⟨h01, h12⟩ := T.sortPerm_le
  set a := T.t (σ 2)
  set b := T.t (σ 1)
  set c := T.t (σ 0)
  have hs : ∀ f : ℝ → ℝ, f (T.t 0) + f (T.t 1) + f (T.t 2) = f c + f b + f a := fun f => by
    have := Equiv.sum_comp σ (fun j => f (T.t j))
    simp only [Fin.sum_univ_three] at this
    simp only [a, b, c]; linarith
  have hp : (1 + T.t 0) * (1 + T.t 1) * (1 + T.t 2) = (1 + a) * (1 + b) * (1 + c) := by
    have := Equiv.prod_comp σ (fun j => 1 + T.t j)
    simp only [Fin.prod_univ_three] at this
    simp only [a, b, c]; rw [← this]; ring
  have hx : T.t i = a ∨ T.t i = b ∨ T.t i = c := by
    have e : T.t i = T.t (σ (σ.symm i)) := by simp
    rw [e]
    generalize σ.symm i = k
    fin_cases k <;> simp [a, b, c]
  have hq : a * b + b * c + c * a = 1 := T.angle_sum_perm σ
  have key := MalfattiChain.num_lt hq (T.pos _).le h01 h12 (T.lt_one _).le
    (x := T.t i) (by rcases hx with h | h | h <;> simp [h])
  have hA := MalfattiChain.area_mul_sq T i
  rw [hp] at hA
  have hs4 : (1 + T.t 0) ^ 4 + (1 + T.t 1) ^ 4 + (1 + T.t 2) ^ 4 = (1 + c) ^ 4 + (1 + b) ^ 4 + (1 + a) ^ 4 :=
    hs (fun x => (1 + x) ^ 4)
  have hP : 0 < ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
    have := T.pos (σ 0); have := T.pos (σ 1); have := T.pos (σ 2); positivity
  have hbest : MalfattiChain.best a b c ≤ greedyArea T 4 := by
    obtain ⟨g1, g2, g3⟩ := greedyArea_four_ge T σ
    exact max_le g1 (max_le g2 g3)
  have hlt : malfattiChainArea T i < MalfattiChain.best a b c := by
    refine lt_of_mul_lt_mul_right ?_ hP.le
    rw [hA]
    unfold MalfattiChain.num at key
    linarith
  exact hlt.trans_le hbest

/-- **Type 4.040 in configuration space.** Three corner discs that touch pairwise, plus a fourth disc in
corner `i` touching the corner-`i` disc from the corner side, have total area less than the best chain
packing of four discs. (The contacts force the Malfatti radii and the chain radius,
`eq_malfattiRadius_of_touch` and `eq_chain_of_touch_same`.) -/
theorem malfattiChain_config_lt_greedyArea (T : Triangle) (ρ : Fin 3 → ℝ) (h0 : ∀ j, 0 ≤ ρ j)
    (h1 : ∀ j, ρ j ≤ 1)
    (htouch : ∀ j, ((T.cornerDisc j (ρ j)).x - (T.cornerDisc (j + 1) (ρ (j + 1))).x) ^ 2
      + ((T.cornerDisc j (ρ j)).y - (T.cornerDisc (j + 1) (ρ (j + 1))).y) ^ 2 = (ρ j + ρ (j + 1)) ^ 2)
    (i : Fin 3) {ρ' : ℝ} (hρ' : 0 ≤ ρ') (hle : ρ' ≤ ρ i)
    (htouch' : ((T.cornerDisc i (ρ i)).x - (T.cornerDisc i ρ').x) ^ 2
      + ((T.cornerDisc i (ρ i)).y - (T.cornerDisc i ρ').y) ^ 2 = (ρ i + ρ') ^ 2) :
    ρ 0 ^ 2 + ρ 1 ^ 2 + ρ 2 ^ 2 + ρ' ^ 2 < greedyArea T 4 := by
  have hm := eq_malfattiRadius_of_touch T ρ h0 h1 htouch
  have hc := eq_chain_of_touch_same T i hρ' hle htouch'
  rw [hm i] at hc
  have : ρ 0 ^ 2 + ρ 1 ^ 2 + ρ 2 ^ 2 + ρ' ^ 2 = malfattiChainArea T i := by
    rw [malfattiChainArea, malfattiPacking_area, hc, hm 0, hm 1, hm 2]
    simp [malfattiArea, Triangle.malfattiRadius]
  rw [this]
  exact malfattiChainArea_lt_greedyArea T i

end Malfatti
