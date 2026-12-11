import Modules.Kill.Region
import Mathlib.Logic.Relation

/-!
# Kill lemma CELL

Let `o` be a disc at corner `X` (touching the two
sides `X + 1`, `X + 2` through `X`), of radius `ρ`. Its **cell** is the triangle cut off from `T` by the
chord through its two touching points (`Kill.cellPoly`):
`{p | ⟪u_{X+1}, p⟫ ≤ 1, ⟪u_{X+2}, p⟫ ≤ 1, ⟪u_{X+1} + u_{X+2}, p⟫ ≥ 2 - ρ (1 - cos 4φ_X)}`.

* The boundary of the cell is covered by `o` and the two sides (`Kill.cell_covered`): a point `p` of the
  chord has `a = ⟪u_{X+1}, p - c_o⟫ ≤ ρ`, `b = ⟪u_{X+2}, p - c_o⟫ ≤ ρ`, `a + b = ρ (1 + κ)`, and then
  `sin² 4φ (ρ² - |p - c_o|²) = 2 (1 + κ) (ρ - a) (ρ - b) ≥ 0` (`κ = cos 4φ_X`).
* So the separation engine of `Modules.Kill.Region` applies with the single wall `o`: a disc other
  than `o` touching a disc with centre in the cell has its centre in the cell.
* A centre in the cell lies in the cone of `X` (and is not the incentre), so the disc does not touch
  side `X` (`Kill.not_touchesSide_of_mem_cell`, from `Triangle.dot_add_r_lt_of_cone`).
* A disc at the same corner with radius `≤ t_X² ρ` has its centre in the cell
  (`Kill.mem_cell_of_corner`), because `2 t² ≤ 1 - cos 4φ`.

**CELL** (`Kill.cell_closed`): every disc reached from a smaller disc `i` at corner `X` by a chain of
touching discs avoiding `o` misses side `X`. For two different discs at the same corner the smaller has
radius at most `t²` times the larger (`Triangle.same_corner_factor`), so the hypothesis is automatic
(`Kill.cell_closed_of_two`).
-/

namespace Malfatti

namespace Kill

open Variational Triangle

variable {T : Triangle} {n : ℕ}

/-! ### The cell polygon -/

/-- The level of the chord of the cell of a disc of radius `ρ` at corner `X`. -/
noncomputable def cellH (T : Triangle) (X : Fin 3) (ρ : ℝ) : ℝ := 2 - ρ * (1 - cos4 (T.t X))

/-- Normals of the three constraints of the cell. -/
noncomputable def cellN (T : Triangle) (X : Fin 3) : Fin 3 → ℝ × ℝ
  | 0 => (-(T.normal (X + 1)).1, -(T.normal (X + 1)).2)
  | 1 => (-(T.normal (X + 2)).1, -(T.normal (X + 2)).2)
  | 2 => ((T.normal (X + 1)).1 + (T.normal (X + 2)).1, (T.normal (X + 1)).2 + (T.normal (X + 2)).2)

/-- Offsets of the three constraints of the cell. -/
noncomputable def cellO (T : Triangle) (X : Fin 3) (ρ : ℝ) : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => -cellH T X ρ

/-- The cell of a disc of radius `ρ` at corner `X`. -/
noncomputable def cellPoly (T : Triangle) (X : Fin 3) (ρ : ℝ) : Poly 3 := ⟨cellN T X, cellO T X ρ⟩

lemma mem_cellPoly_iff {X : Fin 3} {ρ : ℝ} {p : ℝ × ℝ} :
    (cellPoly T X ρ).Mem p ↔ dot (T.normal (X + 1)) p ≤ 1 ∧ dot (T.normal (X + 2)) p ≤ 1 ∧
      cellH T X ρ ≤ dot (T.normal (X + 1)) p + dot (T.normal (X + 2)) p := by
  have v0 : (cellPoly T X ρ).val 0 p = 1 - dot (T.normal (X + 1)) p := by
    simp only [Poly.val, cellPoly, cellN, cellO, dot]; ring
  have v1 : (cellPoly T X ρ).val 1 p = 1 - dot (T.normal (X + 2)) p := by
    simp only [Poly.val, cellPoly, cellN, cellO, dot]; ring
  have v2 : (cellPoly T X ρ).val 2 p
      = dot (T.normal (X + 1)) p + dot (T.normal (X + 2)) p - cellH T X ρ := by
    simp only [Poly.val, cellPoly, cellN, cellO, dot]; ring
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [v0] at h0
    rw [v1] at h1
    rw [v2] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ j
    fin_cases j
    · show 0 ≤ (cellPoly T X ρ).val 0 p
      rw [v0]; linarith
    · show 0 ≤ (cellPoly T X ρ).val 1 p
      rw [v1]; linarith
    · show 0 ≤ (cellPoly T X ρ).val 2 p
      rw [v2]; linarith

/-! ### Trigonometric facts at a corner -/

/-- `-1 < cos 4φ_X`. -/
lemma one_add_cos4_pos (T : Triangle) (X : Fin 3) : 0 < 1 + cos4 (T.t X) := by
  have hs := sin4_pos (T.pos X) (T.lt_one X)
  have hsk := cos4_sq_add_sin4_sq (T.t X)
  nlinarith [sq_nonneg (1 + cos4 (T.t X))]

/-- `cos 4φ_X < 1`. -/
lemma one_sub_cos4_pos (T : Triangle) (X : Fin 3) : 0 < 1 - cos4 (T.t X) := by
  have hs := sin4_pos (T.pos X) (T.lt_one X)
  have hsk := cos4_sq_add_sin4_sq (T.t X)
  nlinarith [sq_nonneg (1 - cos4 (T.t X))]

/-- `2 t² ≤ 1 - cos 4φ = 8 t² / (1 + t²)²` for `0 ≤ t ≤ 1`. -/
lemma two_sq_le_one_sub_cos4 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 2 * t ^ 2 ≤ 1 - cos4 t := by
  have hp : 0 < (1 + t ^ 2) ^ 2 := by positivity
  have e : 1 - cos4 t = 8 * t ^ 2 / (1 + t ^ 2) ^ 2 := by
    unfold cos4; field_simp; ring
  rw [e, le_div_iff₀ hp]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have : (1 + t ^ 2) ^ 2 ≤ 4 := by nlinarith
  nlinarith [sq_nonneg t]

/-- Coordinates of a point in the cone of `X`: `s · (u_{X+1} × p) = ⟪u_{X+2}, p⟫ - κ ⟪u_{X+1}, p⟫` and
`s · (p × u_{X+2}) = ⟪u_{X+1}, p⟫ - κ ⟪u_{X+2}, p⟫`. -/
lemma sin4_mul_cross (T : Triangle) (X : Fin 3) (p : ℝ × ℝ) :
    sin4 (T.t X) * cross (T.normal (X + 1)) p
        = dot (T.normal (X + 2)) p - cos4 (T.t X) * dot (T.normal (X + 1)) p ∧
      sin4 (T.t X) * cross p (T.normal (X + 2))
        = dot (T.normal (X + 1)) p - cos4 (T.t X) * dot (T.normal (X + 2)) p := by
  have hs := T.cross_normal_corner X
  have hk := T.dot_normal_corner X
  have ha := normal_sq T (X + 1)
  have hb := normal_sq T (X + 2)
  rw [← hs, ← hk]
  simp only [cross, dot]
  constructor
  · linear_combination ((T.normal (X + 2)).2 * p.2 + (T.normal (X + 2)).1 * p.1) * ha
  · linear_combination ((T.normal (X + 1)).1 * p.1 + (T.normal (X + 1)).2 * p.2) * hb

/-! ### The four properties of the cell -/

/-- **A centre in the cell lies in the cone of `X`** (for `ρ ≤ 1`), and is not the incentre. -/
lemma cone_of_mem_cell {X : Fin 3} {ρ : ℝ} (hρ : ρ ≤ 1) {p : ℝ × ℝ} (hp : (cellPoly T X ρ).Mem p) :
    0 ≤ cross (T.normal (X + 1)) p ∧ 0 ≤ cross p (T.normal (X + 2)) ∧ p ≠ 0 := by
  rw [mem_cellPoly_iff] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hs := sin4_pos (T.pos X) (T.lt_one X)
  have hk1 := one_add_cos4_pos T X
  have hk2 := one_sub_cos4_pos T X
  obtain ⟨e1, e2⟩ := sin4_mul_cross T X p
  unfold cellH at h3
  have m1 := mul_nonneg hk1.le (sub_nonneg.2 h1)
  have m2 := mul_nonneg hk1.le (sub_nonneg.2 h2)
  have m3 := mul_nonneg hk2.le (sub_nonneg.2 hρ)
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ sin4 (T.t X) * cross (T.normal (X + 1)) p := by rw [e1]; nlinarith
    exact nonneg_of_mul_nonneg_right (by linarith) hs
  · have : 0 ≤ sin4 (T.t X) * cross p (T.normal (X + 2)) := by rw [e2]; nlinarith
    exact nonneg_of_mul_nonneg_right (by linarith) hs
  · rintro rfl
    simp only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at h3
    nlinarith

/-- **C1: a disc with centre in the cell does not touch side `X`.** -/
theorem not_touchesSide_of_mem_cell {X : Fin 3} {ρ : ℝ} (hρ : ρ ≤ 1) {D : Disc} (hD : D.Inside T)
    (hc : (cellPoly T X ρ).Mem D.centre) : ¬ TouchesSide T D X := by
  obtain ⟨h1, h2, h0⟩ := cone_of_mem_cell hρ hc
  have := T.dot_add_r_lt_of_cone X hD h0 h1 h2
  unfold TouchesSide
  exact ne_of_lt this

/-- **The chord is covered by the disc.** If `o` touches the two sides at `X`, every point of the chord
of its cell between the two sides lies in the closed disc `o`. -/
lemma chord_core {s κ a b ρ N : ℝ} (hs : 0 < s) (hsk : s ^ 2 + κ ^ 2 = 1)
    (hN : s ^ 2 * N = a ^ 2 + b ^ 2 - 2 * κ * a * b) (hab : a + b = ρ * (1 + κ)) (ha : a ≤ ρ)
    (hb : b ≤ ρ) (hk : 0 < 1 + κ) : N ≤ ρ ^ 2 := by
  have hb' : b = ρ * (1 + κ) - a := by linarith
  subst hb'
  have key : s ^ 2 * (ρ ^ 2 - N) = 2 * (1 + κ) * (ρ - a) * (ρ - (ρ * (1 + κ) - a)) := by
    linear_combination ρ ^ 2 * hsk - hN
  have h0 : 0 ≤ s ^ 2 * (ρ ^ 2 - N) := by
    rw [key]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have := nonneg_of_mul_nonneg_right h0 (by positivity : 0 < s ^ 2)
  linarith

lemma chord_cover {X : Fin 3} {D : Disc} (h1 : TouchesSide T D (X + 1)) (h2 : TouchesSide T D (X + 2))
    {p : ℝ × ℝ} (hp1 : dot (T.normal (X + 1)) p ≤ 1) (hp2 : dot (T.normal (X + 2)) p ≤ 1)
    (hp : dot (T.normal (X + 1)) p + dot (T.normal (X + 2)) p = cellH T X D.r) :
    sqd p D ≤ D.r ^ 2 := by
  have hs := T.cross_normal_corner X
  have hk := T.dot_normal_corner X
  have ha := normal_sq T (X + 1)
  have hb := normal_sq T (X + 2)
  have hsp := sin4_pos (T.pos X) (T.lt_one X)
  have hsk := cos4_sq_add_sin4_sq (T.t X)
  have hk1 := one_add_cos4_pos T X
  unfold TouchesSide at h1 h2
  unfold cellH at hp
  simp only [dot, Disc.centre, cross] at h1 h2 hp1 hp2 hp hs hk
  unfold sqd
  set a1 := (T.normal (X + 1)).1
  set a2 := (T.normal (X + 1)).2
  set b1 := (T.normal (X + 2)).1
  set b2 := (T.normal (X + 2)).2
  apply chord_core (s := sin4 (T.t X)) (κ := cos4 (T.t X))
    (a := a1 * (p.1 - D.x) + a2 * (p.2 - D.y)) (b := b1 * (p.1 - D.x) + b2 * (p.2 - D.y)) hsp
    (by linarith)
  · rw [← hs, ← hk]
    linear_combination (a1 * (p.1 - D.x) + a2 * (p.2 - D.y)) ^ 2 * hb
      + (b1 * (p.1 - D.x) + b2 * (p.2 - D.y)) ^ 2 * ha
  · linear_combination hp - h1 - h2
  · linarith
  · linarith
  · exact hk1

/-- **The boundary of the cell is covered** by the disc `o` and the two sides at `X`. -/
theorem cell_covered (P : Packing T n) {X : Fin 3} {o : Fin n}
    (h1 : TouchesSide T (P.disc o) (X + 1)) (h2 : TouchesSide T (P.disc o) (X + 2)) :
    (cellPoly T X (P.disc o).r).Covered P (· = o) := by
  intro p hp ⟨j, hj⟩
  have hp' := mem_cellPoly_iff.1 hp
  fin_cases j
  · right
    refine ⟨X + 1, ?_⟩
    have : (cellPoly T X (P.disc o).r).val 0 p = 0 := hj
    simp only [Poly.val, cellPoly, cellN, cellO, dot] at this ⊢
    linarith
  · right
    refine ⟨X + 2, ?_⟩
    have : (cellPoly T X (P.disc o).r).val 1 p = 0 := hj
    simp only [Poly.val, cellPoly, cellN, cellO, dot] at this ⊢
    linarith
  · left
    refine ⟨o, rfl, chord_cover h1 h2 hp'.1 hp'.2.1 ?_⟩
    have : (cellPoly T X (P.disc o).r).val 2 p = 0 := hj
    simp only [Poly.val, cellPoly, cellN, cellO, dot] at this ⊢
    linarith

/-- **C4: a smaller disc at the same corner has its centre in the cell.** -/
lemma mem_cell_of_corner {X : Fin 3} {D : Disc} {ρ : ℝ} (h1 : TouchesSide T D (X + 1))
    (h2 : TouchesSide T D (X + 2)) (hr : 0 ≤ D.r) (hρ : 0 ≤ ρ) (hle : D.r ≤ T.t X ^ 2 * ρ) :
    (cellPoly T X ρ).Mem D.centre := by
  rw [mem_cellPoly_iff]
  unfold TouchesSide at h1 h2
  have ht := two_sq_le_one_sub_cos4 (T.pos X).le (T.lt_one X).le
  have := mul_le_mul_of_nonneg_left ht hρ
  unfold cellH
  refine ⟨by linarith, by linarith, by nlinarith⟩

/-! ### CELL -/

/-- **CELL (closure).** Let `o` and `i` be discs at corner `X` with `r_i ≤ t_X² r_o` (so `i ≠ o`). Every disc
reached from `i` by a chain of touching discs that avoids `o` has its centre in the cell of `o`, so it
does not touch side `X`. The chain is given by any relation `R` whose steps are contacts avoiding `o`. -/
theorem cell_mem (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {X : Fin 3} {i o : Fin n}
    (ho1 : TouchesSide T (P.disc o) (X + 1)) (ho2 : TouchesSide T (P.disc o) (X + 2))
    (hi1 : TouchesSide T (P.disc i) (X + 1)) (hi2 : TouchesSide T (P.disc i) (X + 2))
    (hle : (P.disc i).r ≤ T.t X ^ 2 * (P.disc o).r) {R : Fin n → Fin n → Prop}
    (hR : ∀ u v, R u v → u ≠ o ∧ v ≠ o ∧ Touches (P.disc u) (P.disc v)) :
    ∀ w, Relation.ReflTransGen R i w → (cellPoly T X (P.disc o).r).Mem (P.disc w).centre := by
  have hK := cell_covered P ho1 ho2
  have hi := mem_cell_of_corner hi1 hi2 (hr i).le (hr o).le hle
  intro w hw
  induction hw with
  | refl => exact hi
  | tail _ h ih =>
    obtain ⟨hu, hv, ht⟩ := hR _ _ h
    exact Poly.mem_of_touches hK hr hu hv ih ht

/-- **CELL.** Under the hypotheses of `Kill.cell_mem`, no disc reached from `i` avoiding `o` touches
side `X`. -/
theorem cell_closed (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {X : Fin 3} {i o : Fin n}
    (ho1 : TouchesSide T (P.disc o) (X + 1)) (ho2 : TouchesSide T (P.disc o) (X + 2))
    (hi1 : TouchesSide T (P.disc i) (X + 1)) (hi2 : TouchesSide T (P.disc i) (X + 2))
    (hle : (P.disc i).r ≤ T.t X ^ 2 * (P.disc o).r) {R : Fin n → Fin n → Prop}
    (hR : ∀ u v, R u v → u ≠ o ∧ v ≠ o ∧ Touches (P.disc u) (P.disc v)) :
    ∀ w, Relation.ReflTransGen R i w → ¬ TouchesSide T (P.disc w) X := fun w hw =>
  not_touchesSide_of_mem_cell (Disc.radius_le_one (P.inside o)) (P.inside w)
    (cell_mem P hr ho1 ho2 hi1 hi2 hle hR w hw)

/-- **Two discs at one corner.** Of two different discs at corner `X`, one (the inner one) has radius at
most `t_X²` times the other. -/
theorem inner_of_two (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {X : Fin 3} {a b : Fin n}
    (hab : a ≠ b) (ha1 : TouchesSide T (P.disc a) (X + 1)) (ha2 : TouchesSide T (P.disc a) (X + 2))
    (hb1 : TouchesSide T (P.disc b) (X + 1)) (hb2 : TouchesSide T (P.disc b) (X + 2)) :
    (P.disc a).r ≤ T.t X ^ 2 * (P.disc b).r ∨ (P.disc b).r ≤ T.t X ^ 2 * (P.disc a).r := by
  have h : (P.disc a).NoOverlap (P.disc b) := P.noOverlap hab
  rw [T.eq_cornerDisc_of_touches X ha1 ha2, T.eq_cornerDisc_of_touches X hb1 hb2] at h
  have f := T.same_corner_factor X h
  have ht0 := T.pos X
  have ht1 := T.lt_one X
  have hq1 : T.t X ^ 2 < 1 := by nlinarith
  have hq0 : 0 < T.t X ^ 2 := by positivity
  have hra := hr a
  have hrb := hr b
  rcases le_total (P.disc a).r (P.disc b).r with hle | hle
  · left
    have hneg : T.t X ^ 2 * (P.disc a).r - (P.disc b).r < 0 := by nlinarith
    have := nonpos_of_mul_nonneg_right (by linarith [f] : 0 ≤ (T.t X ^ 2 * (P.disc a).r
      - (P.disc b).r) * ((P.disc a).r - T.t X ^ 2 * (P.disc b).r)) hneg
    linarith
  · right
    have hneg : (P.disc a).r - T.t X ^ 2 * (P.disc b).r > 0 := by nlinarith
    have := nonneg_of_mul_nonneg_left f hneg
    linarith

/-- **CELL for two discs at a corner.** Of two different discs `a`, `b` at corner `X` there is an inner
one `i` and an outer one `o` (`{i, o} = {a, b}`) such that no disc reached from `i` by touching discs
avoiding `o` touches side `X`. -/
theorem cell_closed_of_two (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) {X : Fin 3} {a b : Fin n}
    (hab : a ≠ b) (ha1 : TouchesSide T (P.disc a) (X + 1)) (ha2 : TouchesSide T (P.disc a) (X + 2))
    (hb1 : TouchesSide T (P.disc b) (X + 1)) (hb2 : TouchesSide T (P.disc b) (X + 2)) :
    ∃ i o, ((i = a ∧ o = b) ∨ (i = b ∧ o = a)) ∧ (P.disc i).r ≤ T.t X ^ 2 * (P.disc o).r ∧
      ∀ {R : Fin n → Fin n → Prop}, (∀ u v, R u v → u ≠ o ∧ v ≠ o ∧ Touches (P.disc u) (P.disc v)) →
        ∀ w, Relation.ReflTransGen R i w → ¬ TouchesSide T (P.disc w) X := by
  rcases inner_of_two P hr hab ha1 ha2 hb1 hb2 with h | h
  · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h, fun hR => cell_closed P hr hb1 hb2 ha1 ha2 h hR⟩
  · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, h, fun hR => cell_closed P hr ha1 ha2 hb1 hb2 h hR⟩

end Kill

end Malfatti
