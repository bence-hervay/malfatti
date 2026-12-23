import Definitions.EuclideanGreedy
import Modules.General.GreedySequence
import Modules.Euclidean.Converse

/-!
# Greedy sequences: existence, and the bridge to the normal form

* `exists_isGreedy`: in every non-empty compact set discs can be placed greedily, because there is always a largest disc
  that fits.
* `IsGreedy.exists_normalForm`: a greedy sequence in a triangle `ABC` becomes a greedy sequence `GreedySeq` in the
  normalised triangle, with all radii divided by the inradius.
* `greedyIsOptimal_of_normalForm`: so it is enough to prove optimality in the normal form.
-/

namespace Malfatti.Statement

open Real Metric

/-! ### Existence -/

/-- The discs in a compact set, with the centre and the radius as a point of `Plane × ℝ`, form a compact set. -/
lemma isCompact_discs {S : Set Plane} (hS : IsCompact S) :
    IsCompact {x : Plane × ℝ | 0 ≤ x.2 ∧ closedBall x.1 x.2 ⊆ S} := by
  obtain ⟨e, he⟩ : ∃ e : Plane, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hset : {x : Plane × ℝ | 0 ≤ x.2 ∧ closedBall x.1 x.2 ⊆ S}
      = {x | 0 ≤ x.2} ∩ ⋂ v ∈ closedBall (0 : Plane) 1, {x : Plane × ℝ | x.1 + x.2 • v ∈ S} := by
    ext ⟨p, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mem_closedBall, dist_zero_right]
    refine and_congr_right fun hs => ⟨fun h v hv => h ?_, fun h q hq => ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs]
      exact mul_le_of_le_one_right hs hv
    · rw [mem_closedBall, dist_eq_norm] at hq
      rcases hs.eq_or_lt with h0 | h0
      · have hqp : q = p := by rw [← h0] at hq; exact sub_eq_zero.1 (norm_le_zero_iff.1 hq)
        have := h 0 (by simp)
        rwa [smul_zero, add_zero, ← hqp] at this
      · have := h (s⁻¹ • (q - p)) (by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hs, inv_mul_le_iff₀ h0, mul_one]; exact hq)
        rwa [smul_smul, mul_inv_cancel₀ h0.ne', one_smul, add_sub_cancel] at this
  have hclosed : IsClosed {x : Plane × ℝ | 0 ≤ x.2 ∧ closedBall x.1 x.2 ⊆ S} := by
    rw [hset]
    refine (isClosed_le continuous_const continuous_snd).inter (isClosed_biInter fun v _ => ?_)
    exact hS.isClosed.preimage (by fun_prop)
  refine (hS.prod (isCompact_Icc (a := 0) (b := diam S))).of_isClosed_subset hclosed ?_
  rintro ⟨p, s⟩ ⟨hs, hsub⟩
  have hp : p ∈ S := hsub (mem_closedBall_self hs)
  have hq : p + s • e ∈ S := hsub (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, Real.norm_of_nonneg hs, mul_one])
  have h := dist_le_diam_of_mem hS.isBounded hq hp
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, Real.norm_of_nonneg hs, mul_one] at h
  exact ⟨hp, hs, h⟩

/-- **There is a largest disc that fits**: among the discs in `S` that do not overlap finitely many given discs. -/
lemma exists_largest {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty) {k : ℕ} (D : Fin k → Plane × ℝ) :
    ∃ x : Plane × ℝ, (0 ≤ x.2 ∧ closedBall x.1 x.2 ⊆ S ∧ ∀ j, Disjoint (ball x.1 x.2) (ball (D j).1 (D j).2)) ∧
      ∀ (p : Plane) (s : ℝ), 0 ≤ s → closedBall p s ⊆ S → (∀ j, Disjoint (ball p s) (ball (D j).1 (D j).2)) →
        s ≤ x.2 := by
  -- the discs of positive radius that fit satisfy closed conditions
  set F : Set (Plane × ℝ) := {x | 0 ≤ x.2 ∧ closedBall x.1 x.2 ⊆ S}
    ∩ ⋂ j ∈ {j | 0 < (D j).2}, {x | x.2 + (D j).2 ≤ dist x.1 (D j).1} with hF
  have hFc : IsCompact F := (isCompact_discs hS).inter_right <| isClosed_biInter fun j _ =>
    isClosed_le (by fun_prop) (by fun_prop)
  have hmem : ∀ (p : Plane) (s : ℝ), 0 < s → closedBall p s ⊆ S →
      (∀ j, Disjoint (ball p s) (ball (D j).1 (D j).2)) → (p, s) ∈ F := fun p s hs hsub hdis =>
    ⟨⟨hs.le, hsub⟩, by
      simp only [Set.mem_iInter]
      exact fun j hj => add_le_dist_of_disjoint hs hj (hdis j)⟩
  rcases F.eq_empty_or_nonempty with h0 | h0
  · obtain ⟨p, hp⟩ := hne
    refine ⟨(p, 0), ⟨le_rfl, by simpa using hp, fun j => by simp⟩, fun q s _ hsub hdis => ?_⟩
    by_contra hcon
    have := hmem q s (not_le.1 hcon) hsub hdis
    rw [h0] at this; exact this
  · obtain ⟨x, hx, hmax⟩ := hFc.exists_isMaxOn h0 continuous_snd.continuousOn
    refine ⟨x, ⟨hx.1.1, hx.1.2, fun j => ?_⟩, fun q s hs hsub hdis => ?_⟩
    · rcases lt_or_ge 0 (D j).2 with hj | hj
      · have := Set.mem_iInter₂.1 hx.2 j hj
        exact ball_disjoint_ball this
      · rw [ball_eq_empty.2 hj]; exact Set.disjoint_empty _
    · rcases hs.eq_or_lt with rfl | hs
      · exact hx.1.1
      · exact hmax (hmem q s hs hsub hdis)

/-- A sequence of discs placed greedily in `S`. -/
noncomputable def greedyDisc {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty) : ℕ → Plane × ℝ
  | k => (exists_largest hS hne fun j : Fin k => greedyDisc hS hne j).choose
decreasing_by all_goals exact j.2

/-- **Discs can be placed greedily** in every non-empty compact set. -/
theorem exists_isGreedy {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty) : ∃ c r, IsGreedy S c r := by
  have h : ∀ k, _ := fun k => (exists_largest hS hne fun j : Fin k => greedyDisc hS hne j).choose_spec
  have e : ∀ k, (exists_largest hS hne fun j : Fin k => greedyDisc hS hne j).choose = greedyDisc hS hne k :=
    fun k => by rw [greedyDisc]
  simp only [e] at h
  exact ⟨fun k => (greedyDisc hS hne k).1, fun k => (greedyDisc hS hne k).2, fun k => (h k).1.1, fun k => (h k).1.2.1,
    fun k j hj => (h k).1.2.2 ⟨j, hj⟩, fun k p s hs hsub hdis => (h k).2 p s hs hsub fun j => hdis j j.2⟩

/-- Greedy sequences exist in every triangle. -/
theorem exists_isGreedy_triangle (A B C : Plane) : ∃ c r, IsGreedy (convexHull ℝ {A, B, C}) c r :=
  exists_isGreedy ((Set.toFinite _).isCompact_convexHull ℝ) ⟨A, subset_convexHull ℝ _ (by simp)⟩

/-! ### The normal form -/

/-- **A greedy sequence in `ABC` gives a greedy sequence in the normalised triangle.** -/
theorem IsGreedy.exists_normalForm {A B C : Plane} (hABC : AffineIndependent ℝ ![A, B, C]) {c : ℕ → Plane}
    {r : ℕ → ℝ} (h : IsGreedy (convexHull ℝ {A, B, C}) c r) :
    ∃ (T : Triangle) (ρ : ℝ) (D : ℕ → Disc), 0 < ρ ∧ GreedySeq T D ∧ (∀ k, r k = ρ * (D k).r) ∧
      ∀ (n : ℕ) (c' : Fin n → Plane) (r' : Fin n → ℝ), (∀ i, 0 ≤ r' i) →
        (∀ i, closedBall (c' i) (r' i) ⊆ convexHull ℝ {A, B, C}) →
        (Pairwise fun i j => Disjoint (ball (c' i) (r' i)) (ball (c' j) (r' j))) →
        ∃ P : Packing T n, ∀ i, r' i = ρ * (P.disc i).r := by
  obtain ⟨T, ρ, f, hρ, -, -, hiso, hInside, hinv⟩ := Statement.exists_normalForm A B C hABC
  -- a disc in the normal form; a disc of radius `0` goes to the touching point
  let g : Plane → ℝ → Disc := fun p s => if s = 0 then touchPoint else ⟨(f p).1, (f p).2, s / ρ⟩
  have hgr : ∀ p s, (g p s).r = s / ρ := fun p s => by by_cases h0 : s = 0 <;> simp [g, h0, touchPoint]
  have hgi : ∀ p s, 0 ≤ s → closedBall p s ⊆ convexHull ℝ {A, B, C} → (g p s).Inside T := fun p s hs hsub => by
    by_cases h0 : s = 0
    · simp only [g, h0, ↓reduceIte]; exact touchPoint_inside T
    · simp only [g, h0, ↓reduceIte]; exact hInside p s hs hsub
  have hgn : ∀ p s q t, 0 ≤ s → closedBall p s ⊆ convexHull ℝ {A, B, C} → 0 ≤ t →
      closedBall q t ⊆ convexHull ℝ {A, B, C} → Disjoint (ball p s) (ball q t) → (g p s).NoOverlap (g q t) := by
    intro p s q t hs hsub ht hsub' hdis
    by_cases h0 : s = 0
    · rw [show g p s = touchPoint by simp [g, h0]]
      exact touchPoint_noOverlap (hgi q t ht hsub') (by rw [hgr]; positivity)
    by_cases h1 : t = 0
    · rw [show g q t = touchPoint by simp [g, h1]]
      exact (touchPoint_noOverlap (hgi p s hs hsub) (by rw [hgr]; positivity)).symm
    have hd := add_le_dist_of_disjoint (hs.lt_of_ne' h0) (ht.lt_of_ne' h1) hdis
    have hd2 : (s + t) ^ 2 ≤ dist p q ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
    rw [← hiso] at hd2
    simp only [Disc.NoOverlap, g, h0, h1, ↓reduceIte]
    rw [← add_div, div_pow, div_le_iff₀ (by positivity)]
    linarith
  have hscale : ∀ p s, s = ρ * (g p s).r := fun p s => by rw [hgr]; field_simp
  refine ⟨T, ρ, fun k => g (c k) (r k), hρ, ⟨fun k => ?_, fun k => hgi _ _ (h.nonneg k) (h.subset k), fun k j hj =>
    hgn _ _ _ _ (h.nonneg k) (h.subset k) (h.nonneg j) (h.subset j) (h.disjoint k j hj), fun k E hE hin hno => ?_⟩,
    fun k => hscale _ _, fun n c' r' hr hsub hdis => ⟨⟨fun i => g (c' i) (r' i), fun i => ?_, fun i =>
      hgi _ _ (hr i) (hsub i), fun i j hij => hgn _ _ _ _ (hr i) (hsub i) (hr j) (hsub j) (hdis hij)⟩, fun i =>
      hscale _ _⟩⟩
  · rw [hgr]; exact div_nonneg (h.nonneg k) hρ.le
  · -- a disc of the normalised triangle comes from a disc in `ABC`
    obtain ⟨p, hp, hsub⟩ := hinv E.x E.y E.r hE hin
    rw [hgr, le_div_iff₀ hρ, mul_comm]
    refine h.largest k p (ρ * E.r) (by positivity) hsub fun j hj => ?_
    by_cases h0 : r j = 0
    · rw [h0, ball_zero]; exact Set.disjoint_empty _
    have hno := hno j hj
    simp only [Disc.NoOverlap, g, h0, ↓reduceIte] at hno
    have hd := hiso p (c j)
    rw [hp] at hd
    refine ball_disjoint_ball (abs_le_of_sq_le_sq' ?_ dist_nonneg).2
    rw [← hd]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hno (by positivity))
    field_simp
  · rw [hgr]; exact div_nonneg (hr i) hρ.le

/-- **It is enough to prove optimality in the normal form.** -/
theorem greedyIsOptimal_of_normalForm {n : ℕ} (h : ∀ (T : Triangle) (D : ℕ → Disc), GreedySeq T D →
    ∀ P : Packing T n, P.area ≤ ∑ k ∈ Finset.range n, (D k).r ^ 2) : GreedyIsOptimal n := by
  intro A B C hABC c r hg c' r' hr hsub hdis
  obtain ⟨T, ρ, D, hρ, hD, hrD, hP⟩ := hg.exists_normalForm hABC
  obtain ⟨P, hP⟩ := hP n c' r' hr hsub hdis
  have h1 := mul_le_mul_of_nonneg_left (h T D hD P) (by positivity : 0 ≤ π * ρ ^ 2)
  rw [Packing.area, Finset.mul_sum, Finset.mul_sum] at h1
  simp only [hrD, hP]
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_)) <;> exact Finset.sum_congr rfl fun _ _ => by ring

end Malfatti.Statement
