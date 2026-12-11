import Modules.CaseTree.Classify
import Modules.CaseTree.Decode
import Modules.Three.Cone
import Modules.Three.Side

/-!
# The `n = 4` case tree: Melissen's conjecture for four discs from its leaves

`Malfatti.Four.melissen_four_of_leaves` proves `MelissenConjecture 4` from `MelissenConjecture 3` and
the twenty leaf statements of `Modules.CaseTree.Leaves`. The argument:

1. By `melissen_four_of_rigidOptimal` (given `MelissenConjecture 3`) it suffices to bound the area of a
   rigid optimal packing `P`.
2. Relabel the discs so that the side masks are sorted (`exists_sorted`). The pattern `patOf P` passes
   the rigidity counts (`adm_patOf`).
3. The kernel enumeration `classify` gives a certificate: a tag naming a leaf, and the discs and corners
   it applies to, such that the boolean test of that leaf passes.
4. One lemma per tag (`no_INT`, …, `le_4042`) reads the passed test as the hypotheses of its leaf. A kill
   leaf gives a contradiction, a compare leaf gives the bound.
-/

namespace Malfatti

namespace Four

open Variational

variable {T : Triangle} {P : Packing T 4}

/-! ### Kill tags -/

lemma no_INT (hL : Leaf.Interstice) (hP : P.RigidOptimal) (h : chkINT (patOf P) = true) : False := by
  simp only [chkINT, Bool.and_eq_true, Bool.or_eq_true, ad_true, sd_iff, and_assoc, or_assoc] at h
  obtain ⟨-, t01, -, t02, -, t03, -, t12, -, t13, -, t23, s0, s1, s2, s3⟩ := h
  have hall : ∀ i j : Fin 4, i ≠ j → Touches (P.disc i) (P.disc j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | exact Rigid.touches_symm ‹_›
  obtain ⟨i, hi⟩ := hL T P hP hall
  fin_cases i
  · rcases s0 with h | h | h <;> exact hi _ h
  · rcases s1 with h | h | h <;> exact hi _ h
  · rcases s2 with h | h | h <;> exact hi _ h
  · rcases s3 with h | h | h <;> exact hi _ h

lemma sel4_self (c : Fin 4 → Fin 3) (j : Fin 4) : sel4 (c 0) (c 1) (c 2) (c 3) j = c j := by
  fin_cases j <;> rfl

lemma no_CONE (hL : Leaf.ConeSeparation) (hP : P.RigidOptimal) {I : Fin 4}
    (h : chkCONE (patOf P) I = true) : False := by
  rw [chkCONE, Bool.and_eq_true, inc_iff, Bool.not_eq_true'] at h
  obtain ⟨hI, hno⟩ := h
  have hIeq : P.disc I = Triangle.incircle := T.eq_incircle_of_touches_all hI
  choose c hc using fun j : Fin 4 => T.exists_cone (P.disc j).centre
  have hside : ∀ j, j ≠ I → ¬ TouchesSide T (P.disc j) (c j) := fun j hj => by
    have hov : (P.disc j).NoOverlap Triangle.incircle := hIeq ▸ P.noOverlap hj
    exact T.not_touchesSide_of_cone (c j) (P.inside j) (P.radius_nonneg j) hov (hc j).1 (hc j).2
  have htouch : ∀ j l, j ≠ I → l ≠ I → Touches (P.disc j) (P.disc l) → j ≠ l → c j = c l :=
    fun j l hj hl ht hjl => by
      by_contra hne
      exact hL T P hP I j l (c j) (c l) hIeq hj hl hjl hne (hc j) (hc l) ht
  have hvalid : validCones (patOf P) I (c 0) (c 1) (c 2) (c 3) = true := by
    rw [validCones, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨fun j _ => ?_, fun j _ => ?_⟩
    · rw [sel4_self c j]
      by_cases hj : j = I
      · simp [hj]
      · have h1 : (j.val == I.val) = false := by simpa [Fin.val_inj] using hj
        have h2 : (patOf P).sd j (c j) = false := by
          rw [← Bool.not_eq_true, sd_iff]; exact hside j hj
        simp [h1, h2]
    · rw [List.all_eq_true]
      intro l _
      rw [sel4_self c j, sel4_self c l]
      by_cases hj : j = I
      · simp [hj]
      by_cases hl : l = I
      · simp [hl]
      by_cases ha : (patOf P).ad j l = true
      · obtain ⟨hjl, ht⟩ := (ad_true P j l).1 ha
        simp [htouch j l hj hl ht hjl]
      · simp [ha]
  have hany : ((List.finRange 3).any fun c0 => (List.finRange 3).any fun c1 =>
      (List.finRange 3).any fun c2 => (List.finRange 3).any fun c3 =>
        validCones (patOf P) I c0 c1 c2 c3) = true := by
    simp only [List.any_eq_true, List.mem_finRange, true_and]
    exact ⟨c 0, c 1, c 2, c 3, hvalid⟩
  rw [hany] at hno
  exact Bool.noConfusion hno

lemma touchAvoid_of {o u v : Fin 4} (h1 : u ≠ o) (h2 : v ≠ o) (h3 : u ≠ v)
    (h4 : Touches (P.disc u) (P.disc v)) : TouchAvoid P o u v := by
  unfold TouchAvoid
  exact ⟨h1, h2, h3, h4⟩

lemma reach_false {i o u v : Fin 4} {X : Fin 3}
    (hcell : ∀ w, Relation.TransGen (TouchAvoid P o) i w → ¬ TouchesSide T (P.disc w) X)
    (hio : i ≠ o) (huo : u ≠ o) (hvo : v ≠ o) (h : reach (patOf P) i u v X = true) : False := by
  simp only [reach, Bool.or_eq_true, Bool.and_eq_true, ad_true, sd_iff] at h
  rcases h with ⟨⟨hiu, tiu⟩, hu | ⟨⟨huv, tuv⟩, hv⟩⟩ | ⟨⟨hiv, tiv⟩, hv | ⟨⟨hvu, tvu⟩, hu⟩⟩
  · exact hcell u (.single (touchAvoid_of hio huo hiu tiu)) hu
  · exact hcell v (.tail (.single (touchAvoid_of hio huo hiu tiu)) (touchAvoid_of huo hvo huv tuv)) hv
  · exact hcell v (.single (touchAvoid_of hio hvo hiv tiv)) hv
  · exact hcell u (.tail (.single (touchAvoid_of hio hvo hiv tiv)) (touchAvoid_of hvo huo hvu tvu)) hu

lemma no_PATH (hL : Leaf.CellClosed) (hP : P.RigidOptimal) {a b u v : Fin 4} {X : Fin 3}
    (h : chkPATH (patOf P) a b u v X = true) : False := by
  simp only [chkPATH, Bool.and_eq_true, dist4_iff, corner_iff, and_assoc] at h
  obtain ⟨hd, ha, ha', hb, hb', ra, rb⟩ := h
  obtain ⟨hab, hau, hav, hbu, hbv, -⟩ := hd
  obtain ⟨i, o, hio, hcell⟩ := hL T P hP X a b hab ha ha' hb hb'
  rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact reach_false hcell hab (Ne.symm hbu) (Ne.symm hbv) ra
  · exact reach_false hcell (Ne.symm hab) (Ne.symm hau) (Ne.symm hav) rb

lemma no_ROW3 (hL : Leaf.RowOfThree) (hP : P.RigidOptimal) {a b c v : Fin 4} {k : Fin 3}
    (h : chkROW3 (patOf P) a b c v k = true) : False := by
  simp only [chkROW3, Bool.and_eq_true, Bool.or_eq_true, dist4_iff, ad_true, sd_iff, other_iff,
    and_assoc] at h
  obtain ⟨hd, -, tab, -, tac, -, tbc, sa, sb, sc, oa, ob, oc⟩ := h
  obtain ⟨m, hm, hside, hv⟩ := hL T P hP a b c v k hd tab tac tbc sa sb sc
  have k1 : k + 1 ≠ k := (by decide : ∀ k : Fin 3, k + 1 ≠ k) k
  have k2 : k + 2 ≠ k := (by decide : ∀ k : Fin 3, k + 2 ≠ k) k
  have key : ¬ ((TouchesSide T (P.disc m) (k + 1) ∨ TouchesSide T (P.disc m) (k + 2)) ∨
      v ≠ m ∧ Touches (P.disc v) (P.disc m) ∧
        (TouchesSide T (P.disc v) (k + 1) ∨ TouchesSide T (P.disc v) (k + 2))) := by
    rintro ((h | h) | ⟨-, ht, h | h⟩)
    · exact hside _ k1 h
    · exact hside _ k2 h
    · exact hv ht _ k1 h
    · exact hv ht _ k2 h
  rcases hm with rfl | rfl | rfl
  · exact key oa
  · exact key ob
  · exact key oc

lemma no_MALF (hL : Leaf.MalfattiSeparates) (hP : P.RigidOptimal) {m0 m1 m2 w : Fin 4} {X : Fin 3}
    (h : chkMALF (patOf P) m0 m1 m2 w X = true) : False := by
  simp only [chkMALF, Bool.and_eq_true, dist4_iff, sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hm, hw, -, hwM⟩ := h
  obtain ⟨hinj, hne⟩ := sel3_facts hd
  obtain ⟨hcor, htouch⟩ := malf_imp P hm
  exact hL T P hP (sel3 m0 m1 m2) w X hinj hne hcor htouch hw hwM

lemma no_GAPU (hL : Leaf.GapUnique) (hP : P.RigidOptimal) {I Pp u w : Fin 4} {X k : Fin 3}
    (h : chkGAPU (patOf P) I Pp u w X k = true) : False := by
  simp only [chkGAPU, chainOne, gapAt, Bool.and_eq_true, dist4_iff, sideAt_iff, inc_iff, atC_iff,
    sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hk, hI, hP1, -, hPI, hu, -, huI, -, huP, hw, -, hwI, -, hwP⟩ := h
  obtain ⟨-, -, -, -, -, huw⟩ := hd
  exact hL T P hP I Pp u w X k huw hk hI hP1 hPI hu huI huP hw hwI hwP

lemma no_CYC (hL : Leaf.CornerCycle) (hP : P.RigidOptimal) {a b c d : Fin 4} {X : Fin 3}
    (h : chkCYC (patOf P) a b c d X = true) : False := by
  simp only [chkCYC, Bool.and_eq_true, dist4_iff, atC_iff, ad_true, and_assoc] at h
  obtain ⟨hd, ha, hb, hc, hd', -, tab, -, tbc, -, tcd, -, tda⟩ := h
  obtain ⟨-, hac, -, -, hbd, -⟩ := hd
  exact hL T P hP X a b c d hac hbd ha hb hc hd' tab tbc tcd tda

/-! ### Compare tags -/

lemma le_CHAIN (hL : Leaf.ChainIncircle) (hP : P.RigidOptimal) {I a b c : Fin 4}
    (h : chkCHAIN (patOf P) I a b c = true) : P.area ≤ greedyArea T 4 := by
  simp only [chkCHAIN, Bool.and_eq_true, dist4_iff, inc_iff, nsides_two_iff, and_assoc] at h
  obtain ⟨hd, hI, ha, hb, hc⟩ := h
  refine hL T P hP I hI fun j hj => ?_
  rcases cover4 hd j hj with rfl | rfl | rfl <;> assumption

lemma le_4001 (hL : Leaf.Stacked4001) (hP : P.RigidOptimal) {I Pp Q D : Fin 4} {X k : Fin 3}
    (h : chk4001 (patOf P) I Pp Q D X k = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4001, chainOne, gapAt, Bool.and_eq_true, dist4_iff, sideAt_iff, inc_iff, atC_iff,
    sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hk, hI, hP1, -, hPI, hQ, -, hQI, -, hQP, hD, -, hDP, -, hDQ⟩ := h
  exact hL T P hP I Pp Q D X k hd hk hI hP1 hPI hQ hQI hQP hD hDP hDQ

lemma le_4005 (hL : Leaf.Stacked4005) (hP : P.RigidOptimal) {I Pp Q D : Fin 4} {X k : Fin 3}
    (h : chk4005 (patOf P) I Pp Q D X k = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4005, chainOne, gapAt, Bool.and_eq_true, dist4_iff, sideAt_iff, inc_iff, atC_iff,
    sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hk, hI, hP1, -, hPI, hQ, -, hQI, -, hQP, hD, -, hDI, -, hDQ⟩ := h
  exact hL T P hP I Pp Q D X k hd hk hI hP1 hPI hQ hQI hQP hD hDI hDQ

lemma le_4006 (hL : Leaf.Stacked4006) (hP : P.RigidOptimal) {I Pp Q D : Fin 4} {X k : Fin 3}
    (h : chk4006 (patOf P) I Pp Q D X k = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4006, chainOne, gapAt, Bool.and_eq_true, dist4_iff, sideAt_iff, inc_iff, atC_iff,
    sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hk, hI, hP1, -, hPI, hQ, -, hQI, -, hQP, -, hDI, -, hDP, -, hDQ⟩ := h
  exact hL T P hP I Pp Q D X k hd hk hI hP1 hPI hQ hQI hQP hDI hDP hDQ

lemma le_4007 (hL : Leaf.Stacked4007) (hP : P.RigidOptimal) {I Pp Q Q' : Fin 4} {X : Fin 3}
    (h : chk4007 (patOf P) I Pp Q Q' X = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4007, chainOne, gapAt, Bool.and_eq_true, dist4_iff, inc_iff, atC_iff,
    sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hI, hP1, -, hPI, hQ, -, hQI, -, hQP, hQ', -, hQ'I, -, hQ'P⟩ := h
  exact hL T P hP I Pp Q Q' X hd hI hP1 hPI hQ hQI hQP hQ' hQ'I hQ'P

lemma le_4004 (hL : Leaf.Stacked4004) (hP : P.RigidOptimal) {I Pp P₂ Q : Fin 4} {X k : Fin 3}
    (h : chk4004 (patOf P) I Pp P₂ Q X k = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4004, chainOne, gapAt, Bool.and_eq_true, dist4_iff, sideAt_iff, inc_iff, atC_iff,
    sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hk, hI, hP1, -, hPI, hP2, -, hP2P, hQ, -, hQI, -, hQP⟩ := h
  exact hL T P hP I Pp P₂ Q X k hd hk hI hP1 hPI hP2 hP2P hQ hQI hQP

lemma le_4002 (hL : Leaf.Stacked4002) (hP : P.RigidOptimal) {I Pp P₂ D : Fin 4} {X k : Fin 3}
    (h : chk4002 (patOf P) I Pp P₂ D X k = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4002, chainOne, Bool.and_eq_true, dist4_iff, sideAt_iff, inc_iff, atC_iff,
    sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hk, hI, hP1, -, hPI, hP2, -, hP2P, hD, -, hDP, -, hDP2⟩ := h
  exact hL T P hP I Pp P₂ D X k hd hk hI hP1 hPI hP2 hP2P hD hDP hDP2

lemma le_4008 (hL : Leaf.Stacked4008) (hP : P.RigidOptimal) {I Pp Q C : Fin 4} {X k Y : Fin 3}
    (h : chk4008 (patOf P) I Pp Q C X k Y = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4008, chainOne, gapAt, Bool.and_eq_true, dist4_iff, sideAt_iff, ne3_iff, inc_iff,
    atC_iff, sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hk, hXY, hI, hP1, -, hPI, hQ, -, hQI, -, hQP, hC, -, hCI⟩ := h
  exact hL T P hP I Pp Q C X k Y hd hk hXY hI hP1 hPI hQ hQI hQP hC hCI

lemma le_4012 (hL : Leaf.CornerMalfatti4012) (hP : P.RigidOptimal) {I C E₁ E₂ : Fin 4} {X : Fin 3}
    (h : chk4012 (patOf P) I C E₁ E₂ X = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4012, Bool.and_eq_true, dist4_iff, inc_iff, atC_iff, sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hI, hC, hE₁, -, hE₁I, -, hE₁C, hE₂, -, hE₂I, -, hE₂C, -, hE⟩ := h
  exact hL T P hP I C E₁ E₂ X hd hI hC hE₁ hE₁I hE₁C hE₂ hE₂I hE₂C hE

lemma le_4040 (hL : Leaf.MalfattiChain4040) (hP : P.RigidOptimal) {m0 m1 m2 d : Fin 4} {X : Fin 3}
    (h : chk4040 (patOf P) m0 m1 m2 d X = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4040, Bool.and_eq_true, dist4_iff, atC_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hm, hD, -, hDM⟩ := h
  obtain ⟨hinj, hne⟩ := sel3_facts hd
  obtain ⟨hcor, htouch⟩ := malf_imp P hm
  exact hL T P hP (sel3 m0 m1 m2) d X hinj hne hcor htouch hD hDM

lemma le_4041 (hL : Leaf.MalfattiGap4041) (hP : P.RigidOptimal) {m0 m1 m2 d : Fin 4} {X : Fin 3}
    (h : chk4041 (patOf P) m0 m1 m2 d X = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4041, Bool.and_eq_true, dist4_iff, sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hm, hD, -, hDX, -, hDX2⟩ := h
  obtain ⟨hinj, hne⟩ := sel3_facts hd
  obtain ⟨hcor, htouch⟩ := malf_imp P hm
  exact hL T P hP (sel3 m0 m1 m2) d X hinj hne hcor htouch hD hDX hDX2

lemma le_4043 (hL : Leaf.MalfattiInterstice4043) (hP : P.RigidOptimal) {m0 m1 m2 d : Fin 4}
    (h : chk4043 (patOf P) m0 m1 m2 d = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4043, Bool.and_eq_true, dist4_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hm, -, h0, -, h1, -, h2⟩ := h
  obtain ⟨hinj, hne⟩ := sel3_facts hd
  obtain ⟨hcor, htouch⟩ := malf_imp P hm
  refine hL T P hP (sel3 m0 m1 m2) d hinj hne hcor htouch fun Y => ?_
  fin_cases Y
  exacts [h0, h1, h2]

lemma le_4042 (hL : Leaf.Apex4042) (hP : P.RigidOptimal) {A B C D : Fin 4} {X : Fin 3}
    (h : chk4042 (patOf P) A B C D X = true) : P.area ≤ greedyArea T 4 := by
  simp only [chk4042, Bool.and_eq_true, dist4_iff, atC_iff, sd_iff, ad_true, and_assoc] at h
  obtain ⟨hd, hA, hB, hC, hD, -, hCA, -, hCB, -, hDA, -, hDB, -, hDC⟩ := h
  exact hL T P hP A B C D X hd hA hB hC hD hCA hCB hDA hDB hDC

/-! ### The case tree -/

/-- **The case tree.** Given its leaves, every rigid optimal packing of four discs has at most the
greedy area. -/
theorem area_le_of_leaves
    (hINT : Leaf.Interstice) (hCONE : Leaf.ConeSeparation) (hPATH : Leaf.CellClosed)
    (hROW3 : Leaf.RowOfThree) (hMALF : Leaf.MalfattiSeparates) (hGAPU : Leaf.GapUnique)
    (hCYC : Leaf.CornerCycle) (hCHAIN : Leaf.ChainIncircle)
    (h4001 : Leaf.Stacked4001) (h4005 : Leaf.Stacked4005) (h4006 : Leaf.Stacked4006)
    (h4007 : Leaf.Stacked4007) (h4004 : Leaf.Stacked4004) (h4002 : Leaf.Stacked4002)
    (h4008 : Leaf.Stacked4008) (h4012 : Leaf.CornerMalfatti4012) (h4040 : Leaf.MalfattiChain4040)
    (h4041 : Leaf.MalfattiGap4041) (h4043 : Leaf.MalfattiInterstice4043) (h4042 : Leaf.Apex4042)
    (T : Triangle) (P : Packing T 4) (hP : P.RigidOptimal) : P.area ≤ greedyArea T 4 := by
  obtain ⟨Q, hQ, harea, h01, h12, h23, h3⟩ := exists_sorted P hP
  rw [← harea]
  have hc := classify (patOf Q) h01 h12 h23 h3 (adm_patOf Q hQ)
  generalize certTable (patOf Q).key = c at hc
  obtain ⟨tag, a, b, c, d, X, k, Y⟩ := c
  match tag, hc with
  | 0, hc => exact (no_INT hINT hQ hc).elim
  | 1, hc => exact (no_CONE hCONE hQ hc).elim
  | 2, hc => exact (no_PATH hPATH hQ hc).elim
  | 3, hc => exact (no_ROW3 hROW3 hQ hc).elim
  | 4, hc => exact (no_MALF hMALF hQ hc).elim
  | 5, hc => exact (no_GAPU hGAPU hQ hc).elim
  | 6, hc => exact (no_CYC hCYC hQ hc).elim
  | 7, hc => exact le_CHAIN hCHAIN hQ hc
  | 8, hc => exact le_4001 h4001 hQ hc
  | 9, hc => exact le_4005 h4005 hQ hc
  | 10, hc => exact le_4006 h4006 hQ hc
  | 11, hc => exact le_4007 h4007 hQ hc
  | 12, hc => exact le_4004 h4004 hQ hc
  | 13, hc => exact le_4002 h4002 hQ hc
  | 14, hc => exact le_4008 h4008 hQ hc
  | 15, hc => exact le_4012 h4012 hQ hc
  | 16, hc => exact le_4040 h4040 hQ hc
  | 17, hc => exact le_4041 h4041 hQ hc
  | 18, hc => exact le_4043 h4043 hQ hc
  | 19, hc => exact le_4042 h4042 hQ hc
  | _ + 20, hc => exact absurd hc (by simp [checkCert])

/-- **Melissen's conjecture for four discs, from `n = 3` and the leaves of the case tree.** -/
theorem melissen_four_of_leaves (h3 : MelissenConjecture 3)
    (hINT : Leaf.Interstice) (hCONE : Leaf.ConeSeparation) (hPATH : Leaf.CellClosed)
    (hROW3 : Leaf.RowOfThree) (hMALF : Leaf.MalfattiSeparates) (hGAPU : Leaf.GapUnique)
    (hCYC : Leaf.CornerCycle) (hCHAIN : Leaf.ChainIncircle)
    (h4001 : Leaf.Stacked4001) (h4005 : Leaf.Stacked4005) (h4006 : Leaf.Stacked4006)
    (h4007 : Leaf.Stacked4007) (h4004 : Leaf.Stacked4004) (h4002 : Leaf.Stacked4002)
    (h4008 : Leaf.Stacked4008) (h4012 : Leaf.CornerMalfatti4012) (h4040 : Leaf.MalfattiChain4040)
    (h4041 : Leaf.MalfattiGap4041) (h4043 : Leaf.MalfattiInterstice4043) (h4042 : Leaf.Apex4042) :
    MelissenConjecture 4 :=
  melissen_four_of_rigidOptimal h3 fun T P hP =>
    area_le_of_leaves hINT hCONE hPATH hROW3 hMALF hGAPU hCYC hCHAIN h4001 h4005 h4006 h4007 h4004
      h4002 h4008 h4012 h4040 h4041 h4043 h4042 T P hP

end Four

end Malfatti
