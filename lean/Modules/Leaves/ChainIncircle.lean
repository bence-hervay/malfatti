import Modules.Leaves.Common
import Modules.Three.Corner
import Modules.Comparison.GreedyFour

/-!
# Leaf `ChainIncircle`

The incircle and three discs touching two sides each (greedy types 4.003, 4.009, 4.011 and their
relatives). Each of the three is a corner disc of radius at most `t²` at its corner (it does not overlap the
incircle, which is the corner disc of radius `1`), and two discs at one corner have radius ratio at most
`t²` (`Packing.same_corner_le`). So the discs of one corner form a chain `t², t⁴, t⁶, …` at best, and the area
is at most `1 + t⁴ + t⁸ + t¹²` (three at one corner), `1 + t⁴ + t⁸ + t'⁴` (two and one) or
`1 + t₀⁴ + t₁⁴ + t₂⁴` (one in each corner); each is at most `greedyArea T 4` (`Recursion.triple_le`,
`twoOne_le`, `ones_le`).
-/

namespace Malfatti

namespace Four

open Variational

/-- A chain of three radii below `s`, each at most `s` times the previous one. -/
lemma chain3_sq {s x y z : ℝ} (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hx : x ≤ s)
    (hy : y ≤ s * x) (hz : z ≤ s * y) : x ^ 2 + y ^ 2 + z ^ 2 ≤ s ^ 2 + s ^ 4 + s ^ 6 := by
  have h1 : y ≤ s ^ 2 := hy.trans (by nlinarith)
  have h2 : z ≤ s ^ 3 := hz.trans (by nlinarith)
  have q1 := pow_le_pow_left₀ hx0 hx 2
  have q2 := pow_le_pow_left₀ hy0 h1 2
  have q3 := pow_le_pow_left₀ hz0 h2 2
  have e1 : (s ^ 2) ^ 2 = s ^ 4 := by ring
  have e2 : (s ^ 3) ^ 2 = s ^ 6 := by ring
  linarith

/-- Three radii below `s`, pairwise in ratio at most `s` (a tournament has a Hamiltonian path). -/
lemma three_sq_le {s a b c : ℝ} (hs0 : 0 ≤ s) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a ≤ s) (hb : b ≤ s) (hc : c ≤ s)
    (hab : b ≤ s * a ∨ a ≤ s * b) (hac : c ≤ s * a ∨ a ≤ s * c) (hbc : c ≤ s * b ∨ b ≤ s * c) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ s ^ 2 + s ^ 4 + s ^ 6 := by
  rcases hab with hab | hab <;> rcases hac with hac | hac <;> rcases hbc with hbc | hbc
  all_goals first
    | linarith [chain3_sq hs0 ha0 hb0 hc0 ha ‹b ≤ s * a› ‹c ≤ s * b›]
    | linarith [chain3_sq hs0 ha0 hc0 hb0 ha ‹c ≤ s * a› ‹b ≤ s * c›]
    | linarith [chain3_sq hs0 hb0 ha0 hc0 hb ‹a ≤ s * b› ‹c ≤ s * a›]
    | linarith [chain3_sq hs0 hb0 hc0 ha0 hb ‹c ≤ s * b› ‹a ≤ s * c›]
    | linarith [chain3_sq hs0 hc0 ha0 hb0 hc ‹a ≤ s * c› ‹b ≤ s * a›]
    | linarith [chain3_sq hs0 hc0 hb0 ha0 hc ‹b ≤ s * c› ‹a ≤ s * b›]

/-- Two radii below `s`, in ratio at most `s`. -/
lemma two_sq_le {s p q : ℝ} (hs0 : 0 ≤ s) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hp : p ≤ s) (hq : q ≤ s)
    (h : q ≤ s * p ∨ p ≤ s * q) : p ^ 2 + q ^ 2 ≤ s ^ 2 + s ^ 4 := by
  have e1 : (s ^ 2) ^ 2 = s ^ 4 := by ring
  rcases h with h | h
  · have h1 : q ≤ s ^ 2 := h.trans (by nlinarith)
    have := pow_le_pow_left₀ hp0 hp 2
    have := pow_le_pow_left₀ hq0 h1 2
    linarith
  · have h1 : p ≤ s ^ 2 := h.trans (by nlinarith)
    have := pow_le_pow_left₀ hq0 hq 2
    have := pow_le_pow_left₀ hp0 h1 2
    linarith

lemma sum_perm3 (f : Fin 3 → ℝ) {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    f x + f y + f z = f 0 + f 1 + f 2 := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp at hxy hxz hyz ⊢ <;> ring

variable {T : Triangle}

/-- A disc at a corner, not overlapping the incircle, has radius at most `t²`. -/
lemma r_le_tsq (P : Packing T 4) {i₀ j : Fin 4} (hI : P.disc i₀ = Triangle.incircle) (hj : j ≠ i₀)
    {c : Fin 3} (hc : P.disc j = T.cornerDisc c (P.disc j).r) : (P.disc j).r ≤ T.t c ^ 2 := by
  have hno : (P.disc j).NoOverlap (P.disc i₀) := P.noOverlap hj
  rw [hI, ← T.cornerDisc_one c, hc] at hno
  have h1 := Disc.radius_le_one (P.inside j)
  have h0 := P.radius_nonneg j
  have ht0 := T.pos c
  have ht1 := T.lt_one c
  have hs1 : T.t c ^ 2 < 1 := by nlinarith
  rcases Packing.same_corner_le T c hno with h | h
  · nlinarith
  · linarith

/-- Two discs at the same corner have radius ratio at most `t²`. -/
lemma pair_rel (P : Packing T 4) {j l : Fin 4} (hjl : j ≠ l) {c : Fin 3}
    (hcj : P.disc j = T.cornerDisc c (P.disc j).r) (hcl : P.disc l = T.cornerDisc c (P.disc l).r) :
    (P.disc l).r ≤ T.t c ^ 2 * (P.disc j).r ∨ (P.disc j).r ≤ T.t c ^ 2 * (P.disc l).r := by
  have hno : (P.disc j).NoOverlap (P.disc l) := P.noOverlap hjl
  rw [hcj, hcl] at hno
  simpa using Packing.same_corner_le T c hno

theorem chainIncircle : Leaf.ChainIncircle := by
  intro T P hP i₀ hI h2
  have key : ∀ i : Fin 4, ∃ a b c : Fin 4,
      i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide
  obtain ⟨a, b, c, hia, hib, hic, hab, hac, hbc⟩ := key i₀
  have hd : Distinct4 i₀ a b c := ⟨hia, hib, hic, hab, hac, hbc⟩
  have hIeq : P.disc i₀ = Triangle.incircle := T.eq_incircle_of_touches_all hI
  rw [area_eq_of_distinct P hd, hIeq]
  simp only [Triangle.incircle, one_pow]
  obtain ⟨ca, hca⟩ := P.exists_eq_cornerDisc_of_card_sidesOf (h2 a hia.symm)
  obtain ⟨cb, hcb⟩ := P.exists_eq_cornerDisc_of_card_sidesOf (h2 b hib.symm)
  obtain ⟨cc, hcc⟩ := P.exists_eq_cornerDisc_of_card_sidesOf (h2 c hic.symm)
  have la := r_le_tsq P hIeq hia.symm hca
  have lb := r_le_tsq P hIeq hib.symm hcb
  have lc := r_le_tsq P hIeq hic.symm hcc
  have a0 := P.radius_nonneg a
  have b0 := P.radius_nonneg b
  have c0 := P.radius_nonneg c
  have p4 : ∀ (x : Fin 3) {ρ : ℝ}, 0 ≤ ρ → ρ ≤ T.t x ^ 2 → ρ ^ 2 ≤ T.t x ^ 4 := fun x ρ h0 h => by
    have := pow_le_pow_left₀ h0 h 2
    have e : (T.t x ^ 2) ^ 2 = T.t x ^ 4 := by ring
    linarith
  have e8 : ∀ x : Fin 3, (T.t x ^ 2) ^ 4 = T.t x ^ 8 := fun x => by ring
  have e12 : ∀ x : Fin 3, (T.t x ^ 2) ^ 6 = T.t x ^ 12 := fun x => by ring
  have e4 : ∀ x : Fin 3, (T.t x ^ 2) ^ 2 = T.t x ^ 4 := fun x => by ring
  have s0 : ∀ x : Fin 3, 0 ≤ T.t x ^ 2 := fun x => sq_nonneg _
  by_cases h1 : ca = cb <;> by_cases h2' : ca = cc <;> by_cases h3 : cb = cc
  · -- three in one corner
    subst h1; subst h2'
    have := three_sq_le (s0 ca) a0 b0 c0 la lb lc (pair_rel P hab hca hcb) (pair_rel P hac hca hcc)
      (pair_rel P hbc hcb hcc)
    have := Recursion.triple_le T ca
    rw [e4, e8, e12] at *
    linarith
  · exact absurd (h1.symm.trans h2') h3
  · exact absurd (h1.trans h3) h2'
  · -- a, b at one corner, c at another
    subst h1
    have := two_sq_le (s0 ca) a0 b0 la lb (pair_rel P hab hca hcb)
    have := p4 cc c0 lc
    have := Recursion.twoOne_le T ca cc h2'
    rw [e4, e8] at *
    linarith
  · exact absurd (h2'.trans h3.symm) h1
  · -- a, c at one corner, b at another
    subst h2'
    have := two_sq_le (s0 ca) a0 c0 la lc (pair_rel P hac hca hcc)
    have := p4 cb b0 lb
    have := Recursion.twoOne_le T ca cb h1
    rw [e4, e8] at *
    linarith
  · -- b, c at one corner, a at another
    subst h3
    have := two_sq_le (s0 cb) b0 c0 lb lc (pair_rel P hbc hcb hcc)
    have := p4 ca a0 la
    have := Recursion.twoOne_le T cb ca (Ne.symm h1)
    rw [e4, e8] at *
    linarith
  · -- one in each corner
    have qa := p4 ca a0 la
    have qb := p4 cb b0 lb
    have qc := p4 cc c0 lc
    have hperm : T.t ca ^ 4 + T.t cb ^ 4 + T.t cc ^ 4 = T.t 0 ^ 4 + T.t 1 ^ 4 + T.t 2 ^ 4 :=
      sum_perm3 (fun x => T.t x ^ 4) h1 h2' h3
    have := Recursion.ones_le T
    linarith

end Four

end Malfatti
