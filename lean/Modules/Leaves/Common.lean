import Modules.CaseTree.Leaves

/-!
# Helpers for the leaf proofs

`area_eq_of_distinct`: the area of a four-disc packing, with its discs listed by four distinct labels.
-/

namespace Malfatti

namespace Four

variable {T : Triangle}

lemma cover_of_distinct {a b c d : Fin 4} (h : Distinct4 a b c d) :
    ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d := by
  unfold Distinct4 at h
  revert h
  revert a b c d
  decide

/-- The area of a four-disc packing, with its discs listed by four distinct labels. -/
lemma area_eq_of_distinct (P : Packing T 4) {a b c d : Fin 4} (h : Distinct4 a b c d) :
    P.area = (P.disc a).r ^ 2 + (P.disc b).r ^ 2 + (P.disc c).r ^ 2 + (P.disc d).r ^ 2 := by
  have hu : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact cover_of_distinct h x
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h
  rw [Packing.area, hu, Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]
  ring

/-- Three injective labels and a fourth one outside their range are distinct. -/
lemma distinct_of_injective {M : Fin 3 → Fin 4} {d : Fin 4} (hM : Function.Injective M)
    (hd : ∀ Y, d ≠ M Y) : Distinct4 (M 0) (M 1) (M 2) d :=
  ⟨hM.ne (by decide), hM.ne (by decide), (hd 0).symm, hM.ne (by decide), (hd 1).symm, (hd 2).symm⟩

end Four

end Malfatti
