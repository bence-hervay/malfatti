import Modules.Cores.Normal

/-!
# Corner regions

The region between the two sides at corner `i` and a disc of radius `ρ` that touches both. Shrinking the triangle by the factor `ρ` towards the corner moves the incircle to this disc
(`shrink_incircle`), and the gasket discs in the corner to discs in the region. They are on the inner side of the circle around the corner through the contact points
(`label_apex`), so they do not overlap what is outside of the region.

`corner_region`: corner regions are similar to their normal form `cornerNodes`, and the gasket discs of the normal form can be placed there.
-/

namespace Malfatti

open Triangle LVec TriGap Variational Packing

namespace Cores

variable (T : Triangle) (i : Fin 3)

/-! ### Shrinking towards a corner -/

/-- The homothety with factor `ρ` and centre at corner `i`. -/
noncomputable def shrink (ρ : ℝ) (D : Disc) : Disc :=
  ⟨ρ * D.x + (1 - ρ) * (T.cornerDisc i 0).x, ρ * D.y + (1 - ρ) * (T.cornerDisc i 0).y, ρ * D.r⟩

lemma cornerDisc_eq_mul (ρ : ℝ) : (T.cornerDisc i ρ).x = (1 - ρ) * (T.cornerDisc i 0).x ∧ (T.cornerDisc i ρ).y = (1 - ρ) * (T.cornerDisc i 0).y := by
  simp only [cornerDisc, cornerScale]; constructor <;> ring

lemma shrink_incircle (ρ : ℝ) : shrink T i ρ incircle = T.cornerDisc i ρ := by
  obtain ⟨h1, h2⟩ := cornerDisc_eq_mul T i ρ
  have : T.cornerDisc i ρ = ⟨(T.cornerDisc i ρ).x, (T.cornerDisc i ρ).y, ρ⟩ := rfl
  rw [this, h1, h2]
  simp [shrink, incircle]

lemma shrink_noOverlap {ρ : ℝ} {D E : Disc} (h : D.NoOverlap E) : (shrink T i ρ D).NoOverlap (shrink T i ρ E) := by
  unfold Disc.NoOverlap at *
  have := mul_le_mul_of_nonneg_left h (sq_nonneg ρ)
  simp only [shrink]
  linarith

lemma shrink_inside {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {D : Disc} (h : D.Inside T) : (shrink T i ρ D).Inside T := fun s => by
  have a := mul_le_mul_of_nonneg_left (h s) h0
  have b := mul_le_mul_of_nonneg_left (T.cornerDisc_inside i zero_le_one s) (sub_nonneg.2 h1)
  simp only [shrink, dot, Disc.centre, cornerDisc_r] at *
  linarith

lemma ip_shrink {ρ : ℝ} (hρ : 0 < ρ) {D E : Disc} (hD : 0 < D.r) (hE : 0 < E.r) :
    ip (ofDisc (shrink T i ρ D)) (ofDisc (shrink T i ρ E)) = ip (ofDisc D) (ofDisc E) := by
  rw [ip_ofDisc _ _ (mul_pos hρ hD) (mul_pos hρ hE), ip_ofDisc _ _ hD hE]
  simp only [shrink]
  field_simp
  ring

/-! ### The circle around the corner through the contact points of the incircle -/

/-- The circle around corner `i` that is orthogonal to the incircle. -/
noncomputable def apex : Disc := ⟨(T.cornerDisc i 0).x, (T.cornerDisc i 0).y, T.tangentLength i⟩

lemma apex_r_pos : 0 < (apex T i).r := T.tangentLength_pos i

/-- The distance from the incentre to the corner. -/
lemma corner_sq : (T.cornerDisc i 0).x ^ 2 + (T.cornerDisc i 0).y ^ 2 = 1 + T.tangentLength i ^ 2 := by
  obtain ⟨e1, e2⟩ := T.cornerDisc_frame i false 0
  have h1 := T.along_self i false
  have h2 := T.normal_along i false
  have h3 := T.dot_normal_self (cornerSide i false)
  simp only [dot] at h1 h2 h3
  rw [e1, e2]
  linear_combination h3 + T.tangentLength i ^ 2 * h1 + 2 * T.tangentLength i * h2

lemma chain_apex (j : ℕ) : 0 ≤ ip (ofDisc (T.chainDisc i j)) (ofDisc (apex T i)) := by
  rw [ip_ofDisc _ _ (T.chainDisc_r_pos i j) (apex_r_pos T i)]
  obtain ⟨h1, h2⟩ := cornerDisc_eq_mul T i (T.t i ^ (2 * j))
  have h3 := corner_sq T i
  have h4 := T.chain_r_le_one i j
  have h5 := T.chain_r_pos i j
  refine div_nonneg ?_ (by have := T.chainDisc_r_pos i j; have := apex_r_pos T i; positivity)
  have e : (T.chainDisc i j).r ^ 2 + (apex T i).r ^ 2 - (((T.chainDisc i j).x - (apex T i).x) ^ 2 + ((T.chainDisc i j).y - (apex T i).y) ^ 2)
      = T.tangentLength i ^ 2 * (1 - (T.t i ^ (2 * j)) ^ 2) := by
    simp only [chainDisc, apex, cornerDisc_r]
    rw [h1, h2]
    linear_combination (-(T.t i ^ (2 * j)) ^ 2) * h3
  rw [e]
  exact mul_nonneg (sq_nonneg _) (by nlinarith)

lemma dual_apex (b : Bool) (j : ℕ) : 0 ≤ ip (ofDisc (T.dualDisc i b j)) (ofDisc (apex T i)) := by
  rw [ip_ofDisc _ _ (T.dualDisc_r_pos i b j) (apex_r_pos T i)]
  obtain ⟨e1, e2⟩ := T.cornerDisc_frame i b 0
  have h1 := T.along_self i b
  have h4 := T.dualPos_nonneg i j
  have h5 := T.dualPos_le i j
  refine div_nonneg ?_ (by have := T.dualDisc_r_pos i b j; have := apex_r_pos T i; positivity)
  have e : (T.dualDisc i b j).r ^ 2 + (apex T i).r ^ 2 - (((T.dualDisc i b j).x - (apex T i).x) ^ 2 + ((T.dualDisc i b j).y - (apex T i).y) ^ 2)
      = (T.dualDisc i b j).r ^ 2 + T.dualPos i j * (2 * T.tangentLength i - T.dualPos i j) := by
    simp only [dot] at h1
    simp only [apex, dualDisc]
    rw [e1, e2]
    linear_combination (-(T.tangentLength i - T.dualPos i j) ^ 2) * h1
  rw [e]
  have := mul_nonneg h4 (show 0 ≤ 2 * T.tangentLength i - T.dualPos i j by linarith)
  positivity

/-- **The gasket discs in a corner are on the inner side of the circle around the corner.** -/
lemma label_apex {a : GasketLabel} (ha : InCorner i a) : 0 ≤ ip (ofDisc (a.disc T)) (ofDisc (apex T i)) := by
  rcases a with _ | ⟨k, j⟩ | ⟨k, b, j, p⟩
  · exact absurd ha id
  · obtain rfl : k = i := ha
    exact chain_apex T k (j + 1)
  · obtain rfl : k = i := ha
    have hside : ip (-ofDisc (apex T k)) (ofSide (T.normal (cornerSide k b)) 1) = 0 := by
      have h := T.normal_dot_cornerDisc k b 0
      rw [ip_neg_left, ip_comm, ip_ofSide_ofDisc _ _ (apex_r_pos T k)]
      have : dot (T.normal (cornerSide k b)) (apex T k).centre = 1 := by rw [sub_zero] at h; exact h
      rw [this]; simp
    have hx := chain_apex T k j
    have hy := chain_apex T k (j + 1)
    have hz := dual_apex T k b j
    rw [ip_comm] at hx hy hz
    have hO : Outside 0 (-ofDisc (apex T k)) (T.rootGap k b j) :=
      T.rootGap_outside k b j hside (ip_neg_left _ _) (ip_neg_left _ _) (ip_neg_left _ _) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)
    have := hO.below p
    rw [ip_neg_left] at this
    rw [GasketLabel.ofDisc_gap, ip_comm]
    linarith

/-! ### The normal form -/

/-- The products in the normal form of a corner region. -/
lemma cornerNodes_tri {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Tri (cos4 t) (cornerNodes t 1) (cornerNodes t 2) (cornerNodes t 0) ![0, -t, t * (1 - t ^ 2) / 2, -2 / t] := by
  constructor
  · exact (neg_one_lt_cos4 h0 h1).le
  · exact cos4_lt_one h0 h1
  all_goals simp [cornerNodes, ip, cos4]
  all_goals first | ring1 | (field_simp; ring1)

variable {T i} {n : ℕ} {P : Packing T n}

/-- **Corner regions are similar to their normal form**, and the gasket discs of the normal form can be placed in the region. -/
theorem corner_region (hr : ∀ i, 0 < (P.disc i).r) {k : Fin n} (t : Triple P (.inl (i + 1)) (.inl (i + 2)) (.inr k))
    (hp : Pos P (.inl (i + 1)) (.inl (i + 2)) (.inr k)) {I : Set (Node n)} (hI : ∀ z, z ∈ I ↔ Inner P (.inl (i + 1)) (.inl (i + 2)) (.inr k) z)
    (σ : Equiv.Perm (Fin 3)) (hσ : σ 0 = i) :
    ∃ (c : ℝ) (φ : LVec → LVec), Sim c φ ∧ (∀ j, φ (cornerNodes ((T.perm σ).t 0) j) = P.nodeVec (![.inr k, .inl (i + 1), .inl (i + 2)] j)) ∧
      ∀ l : List GasketLabel, l.Nodup → (∀ a ∈ l, InCorner 0 a) →
        Placed P I ((l.map fun a => (a.disc (T.perm σ)).r / (T.perm σ).t 0 ^ 2).map (· * c⁻¹)) := by
  have hρ := hr k
  have hρ1 : (P.disc k).r ≤ 1 := Disc.radius_le_one (P.inside k)
  have ht0 := T.pos i
  have ht1 := T.lt_one i
  have htT : (T.perm σ).t 0 = T.t i := by rw [perm_t, hσ]
  have hκ : Triple.κ P (.inl (i + 1)) (.inl (i + 2)) = cos4 (T.t i) := (ip_ofSide_ofSide _ _ _ _).trans (T.dot_normal_corner i)
  have htri := t.tri hr
  have hO : 0 < ((2 * (1 - Triple.κ P (.inl (i + 1)) (.inl (i + 2)))⁻¹) • orth (P.nodeVec (.inl (i + 1))) (P.nodeVec (.inl (i + 2))) (P.nodeVec (.inr k))) 2 :=
    mul_pos (t.factor_pos hr) hp
  have hout : ∀ z ∉ I, ip (P.nodeVec z) ((2 * (1 - Triple.κ P (.inl (i + 1)) (.inl (i + 2)))⁻¹) •
      orth (P.nodeVec (.inl (i + 1))) (P.nodeVec (.inl (i + 2))) (P.nodeVec (.inr k))) ≤ 0 := fun z hz => by
    rw [ip_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (t.factor_pos hr).le (not_lt.1 fun h => hz ((hI z).2 h))
  have hfar : ∀ z : Node n, z ≠ .inl (i + 1) → z ≠ .inl (i + 2) → z ≠ .inr k → Far (Triple.κ P (.inl (i + 1)) (.inl (i + 2)))
      (P.nodeVec (.inl (i + 1))) (P.nodeVec (.inl (i + 2))) (P.nodeVec (.inr k)) (P.nodeVec z) := fun z => t.far hr
  generalize (2 * (1 - Triple.κ P (.inl (i + 1)) (.inl (i + 2)))⁻¹) •
      orth (P.nodeVec (.inl (i + 1))) (P.nodeVec (.inl (i + 2))) (P.nodeVec (.inr k)) = O at htri hO hout
  rw [hκ] at htri hfar
  have hdisc : P.disc k = T.cornerDisc i (P.disc k).r := T.eq_cornerDisc_of_touches i t.wu t.vw
  rw [htT]
  generalize hρe : (P.disc k).r = ρ at *
  have hN := cornerNodes_tri ht0 ht1
  have hsq := T.one_sub_sq_pos i
  have hc : 0 < 1 / (ρ * T.t i ^ 2) := by positivity
  refine ⟨1 / (ρ * T.t i ^ 2), _, hN.sim htri hc ?_ ?_ ?_ ?_ hO, ?_, ?_⟩
  · show (0 : ℝ) = _ * 0; rw [mul_zero]
  · show (0 : ℝ) = _ * 0; rw [mul_zero]
  · show 1 / (P.disc k).r = 1 / (ρ * T.t i ^ 2) * T.t i ^ 2
    rw [hρe]; field_simp
  · show 0 < T.t i * (1 - T.t i ^ 2) / 2
    positivity
  · intro j; fin_cases j
    · exact hN.move_d
    · exact hN.move_a
    · exact hN.move_b
  intro l hl hla
  have hcor : ∀ a ∈ l, InCorner i (renLabel σ a) := fun a ha => by
    have := hla a ha
    rcases a with _ | ⟨m, j⟩ | ⟨m, b, j, p⟩
    · exact this
    · exact (congrArg σ (show m = 0 from this)).trans hσ
    · exact (congrArg σ (show m = 0 from this)).trans hσ
  -- the circle around the corner is a positive multiple of `O`
  have hkd : ofDisc (shrink T i ρ incircle) = P.nodeVec (.inr k) := by rw [shrink_incircle, ← hdisc]; rfl
  have hC0 : 0 < (shrink T i ρ (apex T i)).r := mul_pos hρ (apex_r_pos T i)
  have hCside : ∀ b, ip (ofDisc (shrink T i ρ (apex T i))) (ofSide (T.normal (cornerSide i b)) 1) = 0 := fun b => by
    have h := T.normal_dot_cornerDisc i b 0
    rw [ip_comm, ip_ofSide_ofDisc _ _ hC0]
    have : dot (T.normal (cornerSide i b)) (shrink T i ρ (apex T i)).centre = 1 := by
      simp only [dot, Disc.centre, shrink, apex] at h ⊢; linear_combination h
    rw [this]; simp
  have hCk : ip (ofDisc (shrink T i ρ (apex T i))) (P.nodeVec (.inr k)) = 0 := by
    rw [← hkd, ip_shrink T i hρ (apex_r_pos T i) zero_lt_one, ip_ofDisc _ _ (apex_r_pos T i) zero_lt_one]
    have := corner_sq T i
    have e : (apex T i).r ^ 2 + incircle.r ^ 2 - (((apex T i).x - incircle.x) ^ 2 + ((apex T i).y - incircle.y) ^ 2) = 0 := by
      simp only [apex, incircle]; linear_combination -this
    rw [e, zero_div]
  have hCO := htri.eq_smul (hCside false) (hCside true) hCk
  have hm : 0 < ip (ofDisc (shrink T i ρ (apex T i))) O := by
    have h2 := congrFun hCO 2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : 0 < ofDisc (shrink T i ρ (apex T i)) 2 := one_div_pos.2 hC0
    rw [h2] at h3
    exact pos_of_mul_pos_left h3 hO.le
  refine ⟨GasketLabel, fun a => shrink T i ρ ((renLabel σ a).disc T), l, hl, ?_, fun a ha => ?_, fun a _ b _ hab => ?_⟩
  · rw [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    show (a.disc (T.perm σ)).r / T.t i ^ 2 * (1 / (ρ * T.t i ^ 2))⁻¹ = ρ * ((renLabel σ a).disc T).r
    rw [renLabel_r]; field_simp
  · have h0 := GasketLabel.disc_r_pos T (renLabel σ a)
    have h1 : 0 < (shrink T i ρ ((renLabel σ a).disc T)).r := mul_pos hρ h0
    refine ⟨h1, fun z hz => ?_⟩
    have hside : ∀ s, ip (P.nodeVec (.inl s)) (ofDisc (shrink T i ρ ((renLabel σ a).disc T))) ≤ -1 := fun s =>
      (ip_ofSide_le_iff _ _ h1).2 (shrink_inside T i hρ.le hρ1 (GasketLabel.disc_inside T _) s)
    have hk : ip (P.nodeVec (.inr k)) (ofDisc (shrink T i ρ ((renLabel σ a).disc T))) ≤ -1 := by
      rw [← hkd, ip_shrink T i hρ zero_lt_one h0]
      refine (ip_ofDisc_le_iff zero_lt_one h0).2 (GasketLabel.disc_noOverlap T (a := .incircle) fun e => ?_)
      have := hcor a ha
      rw [← e] at this; exact this
    by_cases z1 : z = .inl (i + 1)
    · subst z1; exact hside _
    by_cases z2 : z = .inl (i + 2)
    · subst z2; exact hside _
    by_cases z3 : z = .inr k
    · subst z3; exact hk
    -- what is outside does not overlap what is inside
    rw [ip_comm]
    refine htri.le_neg_one ⟨?_, ?_, ?_⟩ (hfar z z1 z2 z3) ?_ (hout z hz)
    · rw [ip_comm]; exact hside _
    · rw [ip_comm]; exact hside _
    · rw [ip_comm]; exact hk
    · have h2 := label_apex T i (hcor a ha)
      rw [← ip_shrink T i hρ h0 (apex_r_pos T i), hCO, ip_smul_right] at h2
      exact nonneg_of_mul_nonneg_right h2 hm
  · exact shrink_noOverlap T i (GasketLabel.disc_noOverlap T ((renLabel_injective σ).ne hab))

end Cores

end Malfatti
