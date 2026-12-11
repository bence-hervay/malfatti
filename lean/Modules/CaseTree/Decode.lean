import Modules.CaseTree.Bridge

/-!
# Reading the tests of the case tree as geometry

For the pattern `patOf P` of a packing, each boolean building block of the tests in
`Modules.CaseTree.Pattern` is equivalent to (or implies) the geometric statement it encodes
(`atC_iff`, `inc_iff`, `corner_iff`, …). These lemmas turn a passed test into the hypotheses of a leaf.
-/

namespace Malfatti

namespace Four

open Variational

variable {T : Triangle} (P : Packing T 4)

lemma dist4_iff (a b c d : Fin 4) : dist4 a b c d = true ↔ Distinct4 a b c d := by
  unfold Distinct4; revert a b c d; decide

lemma sideAt_iff (X k : Fin 3) : sideAt X k = true ↔ (k = X + 1 ∨ k = X + 2) := by
  revert X k; decide

lemma ne3_iff (X Y : Fin 3) : (!(X.val == Y.val)) = true ↔ X ≠ Y := by
  revert X Y; decide

lemma atC_iff (i : Fin 4) (X : Fin 3) : (patOf P).atC i X = true ↔ AtCorner T (P.disc i) X := by
  rw [Pat.atC, Bool.and_eq_true, sd_iff, sd_iff, AtCorner]

lemma corner_iff (i : Fin 4) (X : Fin 3) :
    (patOf P).corner i X = true ↔ AtCorner T (P.disc i) X ∧ ¬ TouchesSide T (P.disc i) X := by
  rw [Pat.corner, Bool.and_eq_true, atC_iff, Bool.not_eq_true', ← Bool.not_eq_true, sd_iff]

lemma inc_iff (i : Fin 4) : (patOf P).inc i = true ↔ ∀ k, TouchesSide T (P.disc i) k := by
  rw [Pat.inc, Bool.and_eq_true, Bool.and_eq_true, sd_iff, sd_iff, sd_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ k
    fin_cases k
    exacts [h0, h1, h2]
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

lemma other_iff (i : Fin 4) (k : Fin 3) :
    (patOf P).other i k = true ↔ TouchesSide T (P.disc i) (k + 1) ∨ TouchesSide T (P.disc i) (k + 2) := by
  rw [Pat.other, Bool.or_eq_true, sd_iff, sd_iff]

lemma nsides_two_iff (i : Fin 4) : ((patOf P).nsides i == 2) = true ↔ (P.sidesOf i).card = 2 := by
  rw [nsides_patOf, beq_iff_eq]

/-- The simp set that decodes a test. -/
lemma ad_true (i j : Fin 4) :
    (patOf P).ad i j = true ↔ i ≠ j ∧ Touches (P.disc i) (P.disc j) := ad_iff P i j

lemma sel3_facts {m0 m1 m2 w : Fin 4} (h : Distinct4 m0 m1 m2 w) :
    Function.Injective (sel3 m0 m1 m2) ∧ ∀ Y, w ≠ sel3 m0 m1 m2 Y := by
  unfold Distinct4 at h
  revert h
  revert m0 m1 m2 w
  decide

lemma malf_imp {m0 m1 m2 : Fin 4} (h : malf (patOf P) m0 m1 m2 = true) :
    (∀ Y, AtCorner T (P.disc (sel3 m0 m1 m2 Y)) Y) ∧
      ∀ Y, Touches (P.disc (sel3 m0 m1 m2 Y)) (P.disc (sel3 m0 m1 m2 (Y + 1))) := by
  simp only [malf, Bool.and_eq_true, atC_iff, ad_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, ⟨-, h01⟩⟩, ⟨-, h12⟩⟩, ⟨-, h20⟩⟩ := h
  refine ⟨fun Y => ?_, fun Y => ?_⟩
  · fin_cases Y
    exacts [h0, h1, h2]
  · fin_cases Y
    exacts [h01, h12, h20]

lemma cover4 {I a b c : Fin 4} (h : Distinct4 I a b c) : ∀ j, j ≠ I → j = a ∨ j = b ∨ j = c := by
  unfold Distinct4 at h
  revert h
  revert I a b c
  decide

end Four

end Malfatti
