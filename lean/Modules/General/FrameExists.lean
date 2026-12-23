import Modules.General.ContactFull

/-!
# Every packing has a frame

`Frame.exists`: a direction avoiding finitely many lines through the origin exists; a half turn makes exactly one
normal point to the left, because positive multiples of the three normals add up to zero; the bounds `M` and `K` are
chosen large enough.
-/

namespace Malfatti

open Triangle Variational Filter

namespace Packing

variable {T : Triangle} {n : ℕ}

/-- Some direction is orthogonal to none of finitely many nonzero vectors. -/
lemma exists_generic (S : Finset (ℝ × ℝ)) (hS : ∀ w ∈ S, w ≠ 0) : ∃ d : ℝ × ℝ, ∀ w ∈ S, dot d w ≠ 0 := by
  classical
  obtain ⟨τ, hτ⟩ := Infinite.exists_notMem_finset (S.image fun w => -w.1 / w.2)
  refine ⟨(1, τ), fun w hw h => ?_⟩
  simp only [dot, one_mul] at h
  by_cases h2 : w.2 = 0
  · exact hS w hw (Prod.ext (by simpa [h2] using h) h2)
  · exact hτ (Finset.mem_image.2 ⟨w, hw, by rw [div_eq_iff h2]; linarith⟩)

/-- Up to a half turn, exactly one normal points to the left. -/
lemma exists_sign {d : ℝ × ℝ} (h : ∀ s, dot d (T.normal s) ≠ 0) : ∃ (d' : ℝ × ℝ) (b : Fin 3),
    (d' = d ∨ d' = (-d.1, -d.2)) ∧ dot d' (T.normal b) < 0 ∧ 0 < dot d' (T.normal (b + 1)) ∧
      0 < dot d' (T.normal (b + 2)) := by
  have w0 := sin4_pos (T.pos 0) (T.lt_one 0)
  have w1 := sin4_pos (T.pos 1) (T.lt_one 1)
  have w2 := sin4_pos (T.pos 2) (T.lt_one 2)
  have hz : sin4 (T.t 0) * dot d (T.normal 0) + sin4 (T.t 1) * dot d (T.normal 1)
      + sin4 (T.t 2) * dot d (T.normal 2) = 0 := by
    simp only [dot]
    linear_combination d.1 * T.weighted_normals_fst + d.2 * T.weighted_normals_snd
  have hneg : ∀ s, dot (-d.1, -d.2) (T.normal s) = - dot d (T.normal s) := fun s => by simp only [dot]; ring
  rcases lt_or_gt_of_ne (h 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (h 1) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (h 2) with h2 | h2
  · nlinarith [mul_neg_of_pos_of_neg w0 h0, mul_neg_of_pos_of_neg w1 h1, mul_neg_of_pos_of_neg w2 h2]
  · exact ⟨_, 2, Or.inr rfl, by rw [hneg]; exact neg_neg_of_pos h2,
      by rw [hneg]; exact neg_pos.2 h0, by rw [hneg]; exact neg_pos.2 h1⟩
  · exact ⟨_, 1, Or.inr rfl, by rw [hneg]; exact neg_neg_of_pos h1,
      by rw [hneg]; exact neg_pos.2 h2, by rw [hneg]; exact neg_pos.2 h0⟩
  · exact ⟨_, 0, Or.inl rfl, h0, h1, h2⟩
  · exact ⟨_, 0, Or.inr rfl, by rw [hneg]; exact neg_neg_of_pos h0,
      by rw [hneg]; exact neg_pos.2 h1, by rw [hneg]; exact neg_pos.2 h2⟩
  · exact ⟨_, 1, Or.inl rfl, h1, h2, h0⟩
  · exact ⟨_, 2, Or.inl rfl, h2, h0, h1⟩
  · nlinarith [mul_pos w0 h0, mul_pos w1 h1, mul_pos w2 h2]

/-- **Every packing with positive radii has a frame.** -/
theorem Frame.exists (P : Packing T n) (hr : ∀ i, 0 < (P.disc i).r) : Nonempty (Frame P) := by
  classical
  -- a generic direction
  let S : Finset (ℝ × ℝ) := (Finset.univ.image fun s : Fin 3 => T.normal s) ∪
    ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).image fun p => P.ctr p.1 - P.ctr p.2)
  have hS : ∀ w ∈ S, w ≠ 0 := by
    intro w hw h0
    rcases Finset.mem_union.1 hw with h | h
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 h
      have := normal_sq T s
      rw [h0] at this; simp at this
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 h
      have hij : i ≠ j := (Finset.mem_filter.1 hij).2
      have h1 := P.noOverlap hij
      have e1 : (P.disc i).x - (P.disc j).x = 0 := congrArg Prod.fst h0
      have e2 : (P.disc i).y - (P.disc j).y = 0 := congrArg Prod.snd h0
      simp only [Disc.NoOverlap] at h1
      rw [e1, e2] at h1
      nlinarith [hr i, hr j]
  obtain ⟨d₀, hd₀⟩ := exists_generic S hS
  obtain ⟨d, b, hd, hb, hb1, hb2⟩ := exists_sign (T := T) (d := d₀) fun s =>
    hd₀ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
  have hctr : ∀ i j, i ≠ j → dot d (P.ctr i) ≠ dot d (P.ctr j) := by
    intro i j hij h
    have h1 := hd₀ (P.ctr i - P.ctr j) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j), by simp [hij], rfl⟩))
    apply h1
    rcases hd with rfl | rfl
    · simp only [dot, Prod.fst_sub, Prod.snd_sub] at h ⊢; linarith
    · simp only [dot, Prod.fst_sub, Prod.snd_sub] at h ⊢; linarith
  -- the slopes of the two right sides
  have hslope : cross d (T.normal (b + 1)) / dot d (T.normal (b + 1))
      < cross d (T.normal (b + 2)) / dot d (T.normal (b + 2)) := by
    rw [div_lt_div_iff₀ hb1 hb2]
    have h1 := T.cross_normal_succ (b + 1)
    rw [fin3_add_one_add_one] at h1
    have h2 : 0 < cross (T.normal (b + 1)) (T.normal (b + 2)) := by
      rw [h1]; exact sin4_pos (T.pos _) (T.lt_one _)
    have hd2 : 0 < d.1 ^ 2 + d.2 ^ 2 := by
      by_contra h
      have e1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
      have e2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
      simp [dot, e1, e2] at hb
    have h3 := mul_pos hd2 h2
    simp only [cross, dot] at h3 ⊢
    nlinarith
  -- `M` large
  have hM : ∀ᶠ M : ℝ in atTop, 0 < M ∧ (∀ i, -M < dot d (P.ctr i) ∧ dot d (P.ctr i) < M) ∧
      ∀ i j, cross d (P.ctr i) + cross d (T.normal (b + 1)) / dot d (T.normal (b + 1)) * (M - dot d (P.ctr i)) <
        cross d (P.ctr j) + cross d (T.normal (b + 2)) / dot d (T.normal (b + 2)) * (M - dot d (P.ctr j)) := by
    refine (eventually_gt_atTop 0).and ((eventually_all.2 fun i => ?_).and
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
    · filter_upwards [eventually_gt_atTop (-dot d (P.ctr i)), eventually_gt_atTop (dot d (P.ctr i))] with M h1 h2
      exact ⟨by linarith, h2⟩
    · set m₁ := cross d (T.normal (b + 1)) / dot d (T.normal (b + 1))
      set m₂ := cross d (T.normal (b + 2)) / dot d (T.normal (b + 2))
      have hm : 0 < m₂ - m₁ := sub_pos.2 hslope
      filter_upwards [eventually_gt_atTop ((cross d (P.ctr i) - m₁ * dot d (P.ctr i) - cross d (P.ctr j)
        + m₂ * dot d (P.ctr j)) / (m₂ - m₁))] with M h
      rw [div_lt_iff₀ hm] at h
      nlinarith
  obtain ⟨M, hM0, hM1, hM2⟩ := hM.exists
  -- `K` large
  have hK : ∀ᶠ K : ℝ in atTop, 0 < K ∧ ∀ i q, |cross d (P.ctr i)| +
      |cross d (P.dirVec i q) / dot d (P.dirVec i q)| * (2 * M + 1) < K :=
    (eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_all.2 fun q => eventually_gt_atTop _)
  obtain ⟨K, hK0, hK1⟩ := hK.exists
  refine ⟨⟨d, b, M, K, hM0, hK0, hr, hctr, hb, hb1, hb2, hM1, hM2, fun i q s h1 h2 => ?_⟩⟩
  refine lt_of_le_of_lt ((abs_add_le _ _).trans ?_) (hK1 i q)
  rw [abs_mul]
  gcongr
  rw [abs_le]
  have := hM1 i
  constructor <;> linarith [this.1, this.2]

end Packing

end Malfatti
