import Modules.Rigidity.Existence
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Local improvement (locking)

Fix a triangle `T` and finitely many *obstacle* discs `E j`. A disc `D` is **admissible** if it has
non-negative radius, lies in `T` and overlaps no obstacle. In an optimal packing every disc is a
largest admissible disc for the obstacles formed by the other discs (`Packing.Optimal.r_le`), so it
cannot be enlarged by a small motion.

* `exists_larger_of_eventually`: if a family of moved discs is admissible for all small `ε > 0` and
  its radius grows, some admissible disc is larger.
* **Sliding along a side** (`exists_larger_of_slide`). If the disc touches side `k`, and `v` is
  parallel to that side with `⟪m, v⟫ < 0` for the other touched sides and `⟪m, v⟫ ≤ 0` for the
  touched obstacles (`m` the unit vector from the centre towards the contact), move the centre by
  `ε v - ε³ u_k` and grow the radius by `ε³`. The side `k` stays exactly tangent, and a touched
  obstacle opens to second order (`ε² |v|²`) because discs are round.

`Modules.Rigidity.Locked` combines these moves into the full locking statement.
-/

namespace Malfatti

open Filter Topology Triangle

namespace Variational

variable (T : Triangle) {ι : Type*}

/-- `D` is admissible among the obstacles `E`: non-negative radius, inside `T`, no overlap. -/
structure Admissible (E : ι → Disc) (D : Disc) : Prop where
  r_nonneg : 0 ≤ D.r
  inside : D.Inside T
  noOverlap : ∀ j, D.NoOverlap (E j)

/-- `D` touches side `k` of `T`. -/
def TouchesSide (D : Disc) (k : Fin 3) : Prop := dot (T.normal k) D.centre + D.r = 1

/-- `D` touches the disc `E` (their boundaries meet; with `NoOverlap`, externally). -/
def Touches (D E : Disc) : Prop := (D.r + E.r) ^ 2 = (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2

/-- A continuous function that is positive at `0` stays positive for small `ε > 0`. -/
lemma eventually_pos {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε :=
  ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt h

lemma eventually_ε_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin

/-- The moved disc: centre shifted by `a`, radius increased by `δ`. -/
def Disc.shift (D : Disc) (a : ℝ × ℝ) (δ : ℝ) : Disc := ⟨D.x + a.1, D.y + a.2, D.r + δ⟩

/-- If a family of moved discs is eventually admissible, and the radius grows for every `ε > 0`, then
some admissible disc is larger. -/
lemma exists_larger_of_eventually [Finite ι] {E : ι → Disc} {D : Disc} (F : ℝ → Disc)
    (hside : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), dot (T.normal k) (F ε).centre + (F ε).r ≤ 1)
    (hobs : ∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (F ε).NoOverlap (E j))
    (hr : ∀ ε, 0 < ε → D.r < (F ε).r) (hD : 0 ≤ D.r) :
    ∃ D', Admissible T E D' ∧ D.r < D'.r := by
  have h := ((eventually_all.2 hside).and (eventually_all.2 hobs)).and eventually_ε_pos
  obtain ⟨ε, ⟨hs, ho⟩, hε⟩ := h.exists
  exact ⟨F ε, ⟨hD.trans (hr ε hε).le, hs, ho⟩, hr ε hε⟩

/-! ### Second-order move: sliding along a side -/

/-- **Second-order improvement (sliding along side `k`).** Let `v ≠ 0` be parallel to side `k`
(`⟪u_k, v⟫ = 0`), point strictly away from every other touched side, and not towards any touched
obstacle (`⟪c_E - c, v⟫ ≤ 0`). Moving the centre by `ε v - ε³ u_k` and growing the radius by `ε³`
keeps side `k` tangent, opens the other sides to first order and the obstacles to second order. -/
theorem exists_larger_of_slide [Finite ι] {E : ι → Disc} {D : Disc} (hD : Admissible T E D)
    (k : Fin 3) (v : ℝ × ℝ) (hv : v.1 ^ 2 + v.2 ^ 2 ≠ 0) (hvk : dot (T.normal k) v = 0)
    (hside : ∀ l, l ≠ k → TouchesSide T D l → dot (T.normal l) v < 0)
    (hobs : ∀ j, Touches D (E j) → ((E j).x - D.x) * v.1 + ((E j).y - D.y) * v.2 ≤ 0) :
    ∃ D', Admissible T E D' ∧ D.r < D'.r := by
  set u := T.normal k with hu_def
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    have := T.dot_normal_self k; simp only [dot] at this; rw [← hu_def] at this; linarith
  have hvk' : u.1 * v.1 + u.2 * v.2 = 0 := by simpa [dot] using hvk
  refine exists_larger_of_eventually T
    (fun ε => Disc.shift D (ε * v.1 - ε ^ 3 * u.1, ε * v.2 - ε ^ 3 * u.2) (ε ^ 3))
    (fun l => ?_) (fun j => ?_) (fun ε hε => by simp [Disc.shift]; positivity) hD.r_nonneg
  · -- sides
    by_cases hlk : l = k
    · subst hlk
      filter_upwards with ε
      have h := hD.inside l
      simp only [dot, Disc.centre, Disc.shift] at h ⊢
      rw [← hu_def]
      linear_combination h + (-ε ^ 3) * hu + ε * hvk'
    by_cases hl : TouchesSide T D l
    · have ha := hside l hlk hl
      -- `1 + ε (⟪u_l, v⟫ + ε² (1 - ⟪u_l, u_k⟫))`
      filter_upwards [eventually_pos (f := fun ε => -(dot (T.normal l) v
        + ε ^ 2 * (1 - ((T.normal l).1 * u.1 + (T.normal l).2 * u.2)))) (by fun_prop)
        (by simp; linarith), eventually_ε_pos] with ε h1 h2
      unfold TouchesSide at hl
      simp only [dot, Disc.centre, Disc.shift] at hl h1 ⊢
      nlinarith [mul_pos h2 h1]
    · have hlt : dot (T.normal l) D.centre + D.r < 1 := lt_of_le_of_ne (hD.inside l) hl
      filter_upwards [eventually_pos (f := fun ε => 1 - ((T.normal l).1 * (D.x + (ε * v.1 - ε ^ 3 * u.1))
        + (T.normal l).2 * (D.y + (ε * v.2 - ε ^ 3 * u.2)) + (D.r + ε ^ 3))) (by fun_prop)
        (by simp only [dot, Disc.centre] at hlt; simp; linarith)] with ε h1
      simp only [dot, Disc.centre, Disc.shift]
      linarith
  · -- obstacles
    by_cases hj : Touches D (E j)
    · have hb := hobs j hj
      have hv2 : 0 < v.1 ^ 2 + v.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hv)
      -- `|w'|² - R'² = 2 ε β + ε² (|v|² - 2 ε (⟪w, u⟫ + R))` with `β = -⟪c_E - c, v⟫ ≥ 0`
      filter_upwards [eventually_pos (f := fun ε => v.1 ^ 2 + v.2 ^ 2
        - 2 * ε * ((D.x - (E j).x) * u.1 + (D.y - (E j).y) * u.2 + (D.r + (E j).r))) (by fun_prop)
        (by simp; linarith), eventually_ε_pos] with ε h1 h2
      unfold Touches at hj
      unfold Disc.NoOverlap
      simp only [Disc.shift]
      have key : (D.x + (ε * v.1 - ε ^ 3 * u.1) - (E j).x) ^ 2 + (D.y + (ε * v.2 - ε ^ 3 * u.2) - (E j).y) ^ 2
          - (D.r + ε ^ 3 + (E j).r) ^ 2
          = 2 * ε * (-(((E j).x - D.x) * v.1 + ((E j).y - D.y) * v.2))
            + ε ^ 2 * (v.1 ^ 2 + v.2 ^ 2
              - 2 * ε * ((D.x - (E j).x) * u.1 + (D.y - (E j).y) * u.2 + (D.r + (E j).r))) := by
        linear_combination (-1 : ℝ) * hj + ε ^ 6 * hu - 2 * ε ^ 4 * hvk'
      have : 0 ≤ 2 * ε * (-(((E j).x - D.x) * v.1 + ((E j).y - D.y) * v.2)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_pos (pow_pos h2 2) h1]
    · have hlt : (D.r + (E j).r) ^ 2 < (D.x - (E j).x) ^ 2 + (D.y - (E j).y) ^ 2 :=
        lt_of_le_of_ne (hD.noOverlap j) hj
      filter_upwards [eventually_pos (f := fun ε => (D.x + (ε * v.1 - ε ^ 3 * u.1) - (E j).x) ^ 2
        + (D.y + (ε * v.2 - ε ^ 3 * u.2) - (E j).y) ^ 2 - (D.r + ε ^ 3 + (E j).r) ^ 2) (by fun_prop)
        (by simp; linarith)] with ε h1
      unfold Disc.NoOverlap
      simp only [Disc.shift]
      linarith

end Variational

/-! ### Consequences for optimal packings -/

namespace Packing

variable {T : Triangle} {n : ℕ}

/-- Replace disc `i` of a packing by an admissible disc for the other discs. -/
def replace (P : Packing T n) (i : Fin n) (D : Disc)
    (hD : Variational.Admissible T (fun j : {j // j ≠ i} => P.disc j) D) : Packing T n where
  disc := Function.update P.disc i D
  radius_nonneg j := by
    by_cases h : j = i
    · subst h; simpa using hD.r_nonneg
    · simpa [h] using P.radius_nonneg j
  inside j := by
    by_cases h : j = i
    · subst h; simpa using hD.inside
    · simpa [h] using P.inside j
  noOverlap j j' hjj := by
    by_cases h : j = i
    · subst h
      have h' : j' ≠ j := Ne.symm hjj
      simpa [h'] using hD.noOverlap ⟨j', h'⟩
    · by_cases h' : j' = i
      · subst h'; simpa [h] using (hD.noOverlap ⟨j, h⟩).symm
      · simpa [h, h'] using P.noOverlap hjj

/-- **Individual maximality.** In an optimal packing, disc `i` is at least as large as any disc that
fits in the triangle without overlapping the other discs. -/
theorem Optimal.r_le {P : Packing T n} (hP : P.Optimal) (i : Fin n) {D : Disc}
    (hD : Variational.Admissible T (fun j : {j // j ≠ i} => P.disc j) D) : D.r ≤ (P.disc i).r := by
  by_contra hlt
  rw [not_le] at hlt
  have hmore : P.area < (P.replace i D hD).area := by
    unfold area
    apply Finset.sum_lt_sum
    · intro j _
      by_cases h : j = i
      · subst h; simp only [replace, Function.update_self]
        have := P.radius_nonneg j; nlinarith
      · simp [replace, h]
    · exact ⟨i, Finset.mem_univ _, by
        simp only [replace, Function.update_self]
        have := P.radius_nonneg i; nlinarith⟩
  exact absurd (hP _) (not_le.2 hmore)

/-- Disc `i` of a packing is admissible for the other discs. -/
lemma admissible_self (P : Packing T n) (i : Fin n) :
    Variational.Admissible T (fun j : {j // j ≠ i} => P.disc j) (P.disc i) :=
  ⟨P.radius_nonneg i, P.inside i, fun j => P.noOverlap (Ne.symm j.2)⟩

end Packing

end Malfatti
