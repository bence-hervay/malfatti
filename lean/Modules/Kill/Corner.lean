import Modules.Kill.Basic

/-!
# Kill lemma: no 4-cycle of discs at one corner

Discs touching the two sides at corner `X` are corner discs (`Triangle.eq_cornerDisc_of_touches`), and
two of them that touch have radius ratio exactly `t_X²` (`Triangle.same_corner_touch`). Around a 4-cycle
`a - b - c - d - a` either some step is undone by the next (then `r_a = r_c` or `r_b = r_d`, and two
corner discs at the same corner with the same radius coincide), or the four ratios all go the same way
round the cycle, which is impossible as `t² < 1`.
-/

namespace Malfatti

namespace Kill

open Variational Triangle

variable {T : Triangle} {n : ℕ}

/-- `(q x - y) (x - q y) = 0` with `0 < q < 1` gives `y = q x` or `x = q y`; in either case the four radii
around a cycle force `a = c` or `b = d`. -/
lemma cycle_core {q a b c d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h1 : (q * a - b) * (a - q * b) = 0) (h2 : (q * b - c) * (b - q * c) = 0)
    (h3 : (q * c - d) * (c - q * d) = 0) (h4 : (q * d - a) * (d - q * a) = 0) : a = c ∨ b = d := by
  have pa := mul_pos (sub_pos.2 hq1) ha
  have pb := mul_pos (sub_pos.2 hq1) hb
  have pc := mul_pos (sub_pos.2 hq1) hc
  have pd := mul_pos (sub_pos.2 hq1) hd
  rcases mul_eq_zero.1 h1 with h1 | h1 <;> rcases mul_eq_zero.1 h2 with h2 | h2 <;>
    rcases mul_eq_zero.1 h3 with h3 | h3 <;> rcases mul_eq_zero.1 h4 with h4 | h4 <;>
    first
    | (exfalso; nlinarith)
    | (left; nlinarith)
    | (right; nlinarith)

/-- **No 4-cycle at a corner.** Four discs `a, b, c, d` of a packing with positive radii, all touching
the two sides at corner `X`, with `a ≠ c`, `b ≠ d`, cannot touch in the cycle `a - b - c - d - a`. -/
theorem corner_cycle (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) (X : Fin 3) {a b c d : Fin n}
    (hac : a ≠ c) (hbd : b ≠ d)
    (ha : TouchesSide T (P.disc a) (X + 1) ∧ TouchesSide T (P.disc a) (X + 2))
    (hb : TouchesSide T (P.disc b) (X + 1) ∧ TouchesSide T (P.disc b) (X + 2))
    (hc : TouchesSide T (P.disc c) (X + 1) ∧ TouchesSide T (P.disc c) (X + 2))
    (hd : TouchesSide T (P.disc d) (X + 1) ∧ TouchesSide T (P.disc d) (X + 2))
    (hab : Touches (P.disc a) (P.disc b)) (hbc : Touches (P.disc b) (P.disc c))
    (hcd : Touches (P.disc c) (P.disc d)) (hda : Touches (P.disc d) (P.disc a)) : False := by
  have ea := T.eq_cornerDisc_of_touches X ha.1 ha.2
  have eb := T.eq_cornerDisc_of_touches X hb.1 hb.2
  have ec := T.eq_cornerDisc_of_touches X hc.1 hc.2
  have ed := T.eq_cornerDisc_of_touches X hd.1 hd.2
  have f1 := T.same_corner_touch X (ρ := (P.disc a).r) (ρ' := (P.disc b).r)
    (by rw [← ea, ← eb]; exact hab)
  have f2 := T.same_corner_touch X (ρ := (P.disc b).r) (ρ' := (P.disc c).r)
    (by rw [← eb, ← ec]; exact hbc)
  have f3 := T.same_corner_touch X (ρ := (P.disc c).r) (ρ' := (P.disc d).r)
    (by rw [← ec, ← ed]; exact hcd)
  have f4 := T.same_corner_touch X (ρ := (P.disc d).r) (ρ' := (P.disc a).r)
    (by rw [← ed, ← ea]; exact hda)
  have ht0 := T.pos X
  have ht1 := T.lt_one X
  have hq1 : T.t X ^ 2 < 1 := by nlinarith
  -- two corner discs at `X` with the same radius are the same disc, which cannot be a packing pair
  have same : ∀ {i j : Fin n}, i ≠ j → TouchesSide T (P.disc i) (X + 1) →
      TouchesSide T (P.disc i) (X + 2) → TouchesSide T (P.disc j) (X + 1) →
      TouchesSide T (P.disc j) (X + 2) → (P.disc i).r ≠ (P.disc j).r := by
    intro i j hij hi1 hi2 hj1 hj2 hrr
    have h : (P.disc i).NoOverlap (P.disc j) := P.noOverlap hij
    rw [T.eq_cornerDisc_of_touches X hi1 hi2, T.eq_cornerDisc_of_touches X hj1 hj2, hrr] at h
    unfold Disc.NoOverlap at h
    have := hr j
    simp only [cornerDisc_r, sub_self] at h
    nlinarith
  rcases cycle_core (by positivity) hq1 (hr a) (hr b) (hr c) (hr d) f1 f2 f3 f4 with h | h
  · exact same hac ha.1 ha.2 hc.1 hc.2 h
  · exact same hbd hb.1 hb.2 hd.1 hd.2 h

end Kill

end Malfatti
