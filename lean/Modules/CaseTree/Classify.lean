import Modules.CaseTree.CertTable
import Mathlib.Tactic.IntervalCases

/-!
# Every admissible pattern has a certificate (kernel enumeration)

`Malfatti.Four.classify`: for every contact pattern of four discs whose side masks are sorted
(`s0 ≤ s1 ≤ s2 ≤ s3 < 8`) and which passes the rigidity counts (`Pat.adm`), the certificate
`certTable p.key` passes its test (`checkCert`). The proof is an exhaustive check by kernel reduction
(`decide +kernel`) over the `330 · 64 = 21120` sorted patterns, split by the largest mask `s3`.
-/

namespace Malfatti

namespace Four

/-- The test for one pattern: inadmissible, or the certificate is valid. -/
def okPat (p : Pat) : Bool := !p.adm || checkCert p (certTable p.key)

/-- `okPat` for all patterns with sorted masks below `s3` and largest mask `s3`. -/
def okTop (s3 : ℕ) : Bool :=
  (List.range (s3 + 1)).all fun s2 => (List.range (s2 + 1)).all fun s1 =>
    (List.range (s1 + 1)).all fun s0 => [false, true].all fun e01 => [false, true].all fun e02 =>
      [false, true].all fun e03 => [false, true].all fun e12 => [false, true].all fun e13 =>
        [false, true].all fun e23 => okPat ⟨s0, s1, s2, s3, e01, e02, e03, e12, e13, e23⟩

theorem okTop_0 : okTop 0 = true := by decide +kernel
theorem okTop_1 : okTop 1 = true := by decide +kernel
theorem okTop_2 : okTop 2 = true := by decide +kernel
theorem okTop_3 : okTop 3 = true := by decide +kernel
theorem okTop_4 : okTop 4 = true := by decide +kernel
theorem okTop_5 : okTop 5 = true := by decide +kernel
theorem okTop_6 : okTop 6 = true := by decide +kernel
theorem okTop_7 : okTop 7 = true := by decide +kernel

theorem okTop_all : ∀ s3, s3 < 8 → okTop s3 = true := by
  intro s3 h
  interval_cases s3
  exacts [okTop_0, okTop_1, okTop_2, okTop_3, okTop_4, okTop_5, okTop_6, okTop_7]

/-- **Completeness of the case tree (combinatorial part).** Every admissible pattern with sorted side
masks has a valid certificate. -/
theorem classify (p : Pat) (h01 : p.s0 ≤ p.s1) (h12 : p.s1 ≤ p.s2) (h23 : p.s2 ≤ p.s3) (h3 : p.s3 < 8)
    (hadm : p.adm = true) : checkCert p (certTable p.key) = true := by
  have h := okTop_all p.s3 h3
  simp only [okTop, List.all_eq_true, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at h
  have hp := h p.s2 (by omega) p.s1 (by omega) p.s0 (by omega) p.e01 (by cases p.e01 <;> simp)
    p.e02 (by cases p.e02 <;> simp) p.e03 (by cases p.e03 <;> simp) p.e12 (by cases p.e12 <;> simp)
    p.e13 (by cases p.e13 <;> simp) p.e23 (by cases p.e23 <;> simp)
  simpa [okPat, hadm] using hp

end Four

end Malfatti
