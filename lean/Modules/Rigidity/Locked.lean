import Modules.Rigidity.Locking
import Modules.Basic.Chain

/-!
# Locking in full: contact normals are in no closed half-plane

**Theorem** (`Packing.Optimal.locked_dir`). In an optimal packing of any number of discs, for every
disc `D` and every direction `v ≠ 0`, some contact of `D` lies strictly on the `v` side: a touched
side with `⟪u_k, v⟫ > 0` or a touched disc `E` with `⟪c_E - c_D, v⟫ > 0`. Equivalently the contact
normals of every disc are contained in no closed half-plane: every disc is *locked*
(Zalgaller–Los' "rigid", Ninjbat Lemma 1A).

The proof combines three moves (`Modules.Rigidity.Locking` and below):
* all touched sides strictly behind `v`, touched obstacles weakly behind: move by `ε v`, grow by `ε³`
  (`exists_larger_of_weak_halfplane`; obstacles open to second order because discs are round);
* one touched side `k` exactly parallel to `v`: slide along it (`exists_larger_of_slide`).
Two different sides are never both parallel to `v` (the side normals are pairwise independent), so
these cases are exhaustive.
-/

namespace Malfatti

open Filter Topology Triangle

namespace Variational

variable (T : Triangle) {ι : Type*}

/-- **Second-order improvement (obstacles weakly behind).** If every touched side satisfies
`⟪u_k, v⟫ < 0` and every touched obstacle `⟪c_E - c, v⟫ ≤ 0` (with `v ≠ 0`), moving the centre by
`ε v` and growing the radius by `ε³` gives a larger admissible disc. -/
theorem exists_larger_of_weak_halfplane [Finite ι] {E : ι → Disc} {D : Disc} (hD : Admissible T E D)
    (v : ℝ × ℝ) (hv : v.1 ^ 2 + v.2 ^ 2 ≠ 0) (hside : ∀ k, TouchesSide T D k → dot (T.normal k) v < 0)
    (hobs : ∀ j, Touches D (E j) → ((E j).x - D.x) * v.1 + ((E j).y - D.y) * v.2 ≤ 0) :
    ∃ D', Admissible T E D' ∧ D.r < D'.r := by
  refine exists_larger_of_eventually T (fun ε => Disc.shift D (ε * v.1, ε * v.2) (ε ^ 3))
    (fun k => ?_) (fun j => ?_) (fun ε hε => by simp [Disc.shift]; positivity) hD.r_nonneg
  · by_cases hk : TouchesSide T D k
    · have ha := hside k hk
      filter_upwards [eventually_pos (f := fun ε => -(dot (T.normal k) v + ε ^ 2)) (by fun_prop)
        (by simp; linarith), eventually_ε_pos] with ε h1 h2
      unfold TouchesSide at hk
      simp only [dot, Disc.centre, Disc.shift] at hk h1 ⊢
      nlinarith [mul_pos h2 h1]
    · have hlt : dot (T.normal k) D.centre + D.r < 1 := lt_of_le_of_ne (hD.inside k) hk
      filter_upwards [eventually_pos (f := fun ε => 1 - ((T.normal k).1 * (D.x + ε * v.1)
        + (T.normal k).2 * (D.y + ε * v.2) + (D.r + ε ^ 3))) (by fun_prop)
        (by simp only [dot, Disc.centre] at hlt; simp; linarith)] with ε h1
      simp only [dot, Disc.centre, Disc.shift]
      linarith
  · by_cases hj : Touches D (E j)
    · have hb := hobs j hj
      -- `|w + ε v|² - (R + ε³)² = 2 ε β + ε² (|v|² - 2 R ε - ε⁴)` with `β = -⟪c_E - c, v⟫ ≥ 0`
      filter_upwards [eventually_pos (f := fun ε => v.1 ^ 2 + v.2 ^ 2 - 2 * (D.r + (E j).r) * ε - ε ^ 4)
        (by fun_prop) (by simp; exact lt_of_le_of_ne (by positivity) (Ne.symm hv)),
        eventually_ε_pos] with ε h1 h2
      unfold Touches at hj
      unfold Disc.NoOverlap
      simp only [Disc.shift]
      have key : (D.x + ε * v.1 - (E j).x) ^ 2 + (D.y + ε * v.2 - (E j).y) ^ 2
          - (D.r + ε ^ 3 + (E j).r) ^ 2
          = 2 * ε * (-(((E j).x - D.x) * v.1 + ((E j).y - D.y) * v.2))
            + ε ^ 2 * (v.1 ^ 2 + v.2 ^ 2 - 2 * (D.r + (E j).r) * ε - ε ^ 4) := by
        linear_combination (-1 : ℝ) * hj
      have : 0 ≤ 2 * ε * (-(((E j).x - D.x) * v.1 + ((E j).y - D.y) * v.2)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_pos (pow_pos h2 2) h1]
    · have hlt : (D.r + (E j).r) ^ 2 < (D.x - (E j).x) ^ 2 + (D.y - (E j).y) ^ 2 :=
        lt_of_le_of_ne (hD.noOverlap j) hj
      filter_upwards [eventually_pos (f := fun ε => (D.x + ε * v.1 - (E j).x) ^ 2
        + (D.y + ε * v.2 - (E j).y) ^ 2 - (D.r + ε ^ 3 + (E j).r) ^ 2) (by fun_prop)
        (by simp; linarith)] with ε h1
      unfold Disc.NoOverlap
      simp only [Disc.shift]
      linarith

/-- No direction `v ≠ 0` is parallel to two different sides. -/
lemma not_parallel_two_sides {k l : Fin 3} (hkl : k ≠ l) {v : ℝ × ℝ} (hk : dot (T.normal k) v = 0)
    (hl : dot (T.normal l) v = 0) : v.1 ^ 2 + v.2 ^ 2 = 0 := by
  have hs : cross (T.normal k) (T.normal l) ≠ 0 := by
    rcases fin3_ne_cases hkl with rfl | rfl
    · rw [T.cross_normal_succ]; exact (sin4_pos (T.pos _) (T.lt_one _)).ne'
    · have h := T.cross_normal_succ l
      have : cross (T.normal (l + 1)) (T.normal l) = -cross (T.normal l) (T.normal (l + 1)) := by
        simp only [cross]; ring
      rw [this, h, neg_ne_zero]; exact (sin4_pos (T.pos _) (T.lt_one _)).ne'
  simp only [dot, cross] at hk hl hs
  have h1 : ((T.normal k).1 * (T.normal l).2 - (T.normal k).2 * (T.normal l).1) * v.1 = 0 := by
    linear_combination (T.normal l).2 * hk - (T.normal k).2 * hl
  have h2 : ((T.normal k).1 * (T.normal l).2 - (T.normal k).2 * (T.normal l).1) * v.2 = 0 := by
    linear_combination (T.normal k).1 * hl - (T.normal l).1 * hk
  rw [(mul_eq_zero.1 h1).resolve_left hs, (mul_eq_zero.1 h2).resolve_left hs]; ring

/-- **Closed half-plane improvement.** If all contact normals of an admissible disc lie in the closed
half-plane `{m | ⟪m, v⟫ ≤ 0}` for some `v ≠ 0`, the disc can be moved and enlarged. -/
theorem exists_larger_of_closed_halfplane [Finite ι] {E : ι → Disc} {D : Disc}
    (hD : Admissible T E D) (v : ℝ × ℝ) (hv : v.1 ^ 2 + v.2 ^ 2 ≠ 0)
    (hside : ∀ k, TouchesSide T D k → dot (T.normal k) v ≤ 0)
    (hobs : ∀ j, Touches D (E j) → ((E j).x - D.x) * v.1 + ((E j).y - D.y) * v.2 ≤ 0) :
    ∃ D', Admissible T E D' ∧ D.r < D'.r := by
  by_cases h : ∃ k, TouchesSide T D k ∧ dot (T.normal k) v = 0
  · obtain ⟨k, -, hk0⟩ := h
    refine exists_larger_of_slide T hD k v hv hk0 (fun l hlk hl => ?_) hobs
    exact lt_of_le_of_ne (hside l hl) fun h0 => hv (not_parallel_two_sides T hlk h0 hk0)
  · push Not at h
    exact exists_larger_of_weak_halfplane T hD v hv
      (fun k hk => lt_of_le_of_ne (hside k hk) (h k hk)) hobs

end Variational

namespace Packing

variable {T : Triangle} {n : ℕ}

open Variational in
/-- **Locking (full form).** In an optimal packing, for every disc `i` and every direction `v ≠ 0`,
some contact of disc `i` lies strictly on the `v` side. So the contact normals of every disc lie in no
closed half-plane (they positively span the plane). -/
theorem Optimal.locked_dir {P : Packing T n} (hP : P.Optimal) (i : Fin n) (v : ℝ × ℝ)
    (hv : v.1 ^ 2 + v.2 ^ 2 ≠ 0) :
    (∃ k, TouchesSide T (P.disc i) k ∧ 0 < dot (T.normal k) v) ∨
    (∃ j, j ≠ i ∧ Touches (P.disc i) (P.disc j) ∧
      0 < ((P.disc j).x - (P.disc i).x) * v.1 + ((P.disc j).y - (P.disc i).y) * v.2) := by
  by_contra h
  push Not at h
  obtain ⟨hside, hobs⟩ := h
  obtain ⟨D', hD', hlt⟩ := exists_larger_of_closed_halfplane T (P.admissible_self i) v hv hside
    (fun j hj => hobs j j.2 hj)
  exact absurd (hP.r_le i hD') (not_le.2 hlt)

end Packing

end Malfatti
