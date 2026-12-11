import Modules.Rigidity.Locking

/-!
# Descartes' circle theorem from a Gram determinant

**Theorem** (`descartes`). If the discs `A`, `B`, `C` touch pairwise and `D` touches all three (externally,
in the sense of `Variational.Touches`), then with `a, b, c, r` their radii

  `(a b c + r (a b + b c + c a))² = 2 ((a b c)² + r² (a² b² + b² c² + c² a²))`.

Dividing by `(a b c r)²` this is Descartes' relation `(k + k_A + k_B + k_C)² = 2 (k² + k_A² + k_B² + k_C²)`
for the curvatures.

Proof. The vectors `p, q, w` from the centre of `D` to the centres of `A, B, C` live in the plane, so their
Gram determinant vanishes (a polynomial identity, `gram_det_eq_zero`). The contacts give every entry:
`|p|² = (a + r)²` and `⟪p, q⟫ = (|p|² + |q|² - |p - q|²)/2 = r² + r (a + b) - a b`. The determinant then
equals four times the difference of the two sides above (checked by `ring`).
-/

namespace Malfatti

open Variational

namespace Descartes

/-- Three vectors in the plane have vanishing Gram determinant. -/
lemma gram_det_eq_zero (p q w : ℝ × ℝ) :
    dot p p * (dot q q * dot w w - dot q w ^ 2) - dot p q * (dot p q * dot w w - dot q w * dot p w)
      + dot p w * (dot p q * dot q w - dot q q * dot p w) = 0 := by
  simp only [dot]; ring

/-- The Gram entries of two contacts. -/
lemma dot_of_touches {A B D : Disc} (hA : Touches D A) (hB : Touches D B) (hAB : Touches A B) :
    dot (A.x - D.x, A.y - D.y) (B.x - D.x, B.y - D.y) = D.r ^ 2 + D.r * (A.r + B.r) - A.r * B.r := by
  unfold Touches at hA hB hAB
  simp only [dot]
  linear_combination (-hA - hB + hAB) / 2

lemma dot_self_of_touches {A D : Disc} (hA : Touches D A) :
    dot (A.x - D.x, A.y - D.y) (A.x - D.x, A.y - D.y) = (D.r + A.r) ^ 2 := by
  unfold Touches at hA
  simp only [dot]
  linear_combination -hA

end Descartes

open Descartes in
/-- **Descartes' circle theorem** (radius form). -/
theorem descartes {A B C D : Disc} (hAB : Touches A B) (hBC : Touches B C) (hCA : Touches C A)
    (hDA : Touches D A) (hDB : Touches D B) (hDC : Touches D C) :
    (A.r * B.r * C.r + D.r * (A.r * B.r + B.r * C.r + C.r * A.r)) ^ 2
      = 2 * ((A.r * B.r * C.r) ^ 2 + D.r ^ 2 * (A.r ^ 2 * B.r ^ 2 + B.r ^ 2 * C.r ^ 2 + C.r ^ 2 * A.r ^ 2)) := by
  have h := gram_det_eq_zero (A.x - D.x, A.y - D.y) (B.x - D.x, B.y - D.y) (C.x - D.x, C.y - D.y)
  have hCA' : Touches A C := by unfold Touches at hCA ⊢; linarith
  rw [dot_self_of_touches hDA, dot_self_of_touches hDB, dot_self_of_touches hDC,
    dot_of_touches hDA hDB hAB, dot_of_touches hDB hDC hBC, dot_of_touches hDA hDC hCA'] at h
  linear_combination h / 4

end Malfatti
