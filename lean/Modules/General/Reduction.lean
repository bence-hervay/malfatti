import Modules.General.Compile
import Modules.General.Gasket
import Modules.Euclidean.Realize
import Modules.Rigidity.Reduce

/-!
# From the certificates to the theorem

For a fixed number `n` of discs two finite computations are needed:

* `run n (leafOk n graphs) = true`: every triangulation is *stacked* (its discs are inserted one after the other in
  gaps between three touching nodes) or belongs to the list `graphs`;
* `G.Loses n` for each graph in the list: a packing with this contact graph is worse than `n` explicit discs of the
  Apollonian gasket.

Then the discs of every optimal packing are discs of the gasket (`gasket_of_run`), and if this holds for all smaller
numbers of discs as well, the greedy packing is optimal (`greedy_optimal`).
-/

namespace Malfatti

open Real Search

/-! ### Stacked triangulations -/

namespace Search

lemma sameList_sound {α : Type} {same : α → α → Bool} (h : ∀ a b, same a b = true → a = b) :
    ∀ l m, sameList same l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, hs => by
    simp only [sameList, Bool.and_eq_true] at hs
    rw [h a b hs.1, sameList_sound h l m hs.2]

lemma sameNode_sound (a b : ℕ × List (ℕ × ℕ) × List ℕ) (h : sameNode a b = true) : a = b := by
  simp only [sameNode, Bool.and_eq_true] at h
  refine Prod.ext (beq_iff.1 h.1) (Prod.ext (sameList_sound (fun p q hpq => ?_) _ _ h.2.1)
    (sameList_sound (fun p q => beq_iff.1) _ _ h.2.2))
  simp only [Bool.and_eq_true] at hpq
  exact Prod.ext (beq_iff.1 hpq.1) (beq_iff.1 hpq.2)

end Search

section Stacked

variable {T : Triangle} {n : ℕ} {P : Packing T n}

lemma gap_sides : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → P.Gap (.inl a) (.inl b) (.inl c) none := by
  have h0 : P.Gap (.inl 0) (.inl 1) (.inl 2) none := .outer
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hac
    | exact h0
    | exact h0.rotate
    | exact h0.rotate.rotate
    | exact h0.swap
    | exact h0.swap.rotate
    | exact h0.swap.rotate.rotate

/-- Every disc found by filling a gap is a disc of the gasket. -/
lemma fill_sound (hr : ∀ d, 0 < (P.disc d).r) {th : Faces} {μ : ℕ → Node n}
    (hadj : ∀ {u v w}, (u, v, w) ∈ th → P.Adj (μ u) (μ v)) (hdisc : ∀ a, 3 ≤ a → a < n + 3 → ∃ i, μ a = .inr i)
    (hinj : ∀ a < n + 3, ∀ b < n + 3, μ a = μ b → a = b) :
    ∀ (f x y z opp : ℕ), P.Gap (μ x) (μ y) (μ z) (μ opp).getRight? → z < n + 3 → x < n + 3 → y < n + 3 →
      opp < n + 3 → ∀ d ∈ fill n th f x y z opp, ∃ i, μ (d + 3) = .inr i ∧ P.disc i ∈ Gasket T
  | 0, _, _, _, _, _, _, _, _, _, d, hd => by simp [fill] at hd
  | f + 1, x, y, z, opp, hgap, hz, hx, hy, ho, d, hd => by
    rw [fill] at hd
    split at hd
    · simp at hd
    · next e he =>
      have h1 := List.find?_some he
      have hen := List.mem_range.1 (List.mem_of_find?_eq_some he)
      simp only [Bool.and_eq_true, Bool.not_eq_true', linked] at h1
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
      obtain ⟨i, hi⟩ := hdisc (e + 3) (by omega) (by omega)
      have link : ∀ {x}, (find th x (e + 3)).beq 0 = false → P.Adj (μ x) (.inr i) := fun {x} h => by
        rcases hf : find th x (e + 3) with _ | w
        · rw [hf] at h; exact absurd h (by simp)
        · rw [← hi]; exact hadj (find_eq_succ hf)
      have hne : some i ≠ (μ opp).getRight? := fun h => by
        rcases hq : μ opp with s | j
        · rw [hq] at h; simp at h
        · rw [hq] at h
          have hij : i = j := by simpa using h
          have := hinj _ ho (e + 3) (by omega) (by rw [hq, hi, hij])
          rw [this, Nat.beq_refl] at h1; exact absurd h1 (by simp)
      have a1 := link h2
      have a2 := link h3
      have a3 := link h4
      have he3 : e + 3 < n + 3 := by omega
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨i, hi, hgap.mem_gasket hr a1 a2 a3 hne⟩
      rcases List.mem_append.1 hd with hd | hd
      · rcases List.mem_append.1 hd with hd | hd
        · exact fill_sound hr hadj hdisc hinj f x y (e + 3) z (by rw [hi]; exact hgap.insert a1 a2 a3 hne)
            he3 hx hy hz d hd
        · exact fill_sound hr hadj hdisc hinj f y z (e + 3) x
            (by rw [hi]; exact hgap.rotate.insert a2 a3 a1 hne) he3 hy hz hx d hd
      · exact fill_sound hr hadj hdisc hinj f z x (e + 3) y
          (by rw [hi]; exact hgap.rotate.rotate.insert a3 a1 a2 hne) he3 hz hx hy d hd

end Stacked

/-! ### Graphs that lose -/

namespace ExplicitLabel

/-- The radius of an explicit gasket disc, from the angles `φ`. -/
noncomputable def rad (φ : Fin 3 → ℝ) : ExplicitLabel → ℝ
  | incircle => 1
  | chain i j => tan (φ i) ^ (2 * (j + 1))
  | side i _ j => (tan (φ i) ^ (j + 1) / (1 + tan (φ i))) ^ 2

/-- Rename the corners. -/
def ren (σ : Equiv.Perm (Fin 3)) : ExplicitLabel → ExplicitLabel
  | incircle => incircle
  | chain i j => chain (σ i) j
  | side i b j => side (σ i) b j

lemma ren_injective (σ : Equiv.Perm (Fin 3)) : Function.Injective (ren σ) := by
  rintro (_ | ⟨i, j⟩ | ⟨i, b, j⟩) (_ | ⟨k, l⟩ | ⟨k, c, l⟩) h <;> simp_all [ren]

lemma radius_ren (T : Triangle) (σ : Equiv.Perm (Fin 3)) (a : ExplicitLabel) :
    (a.ren σ).radius T = a.rad fun s => T.phi (σ s) := by
  rcases a with _ | ⟨i, j⟩ | ⟨i, b, j⟩ <;> simp [ren, rad, radius, Triangle.tan_phi]

end ExplicitLabel

/-- Packings with contact graph `G` are worse than some `n` explicit discs of the gasket, for all triangles with
`φ 0 ≥ φ 1 ≥ φ 2`. -/
def Graph.Loses (G : Graph) (n : ℕ) : Prop :=
  ∀ φ : Fin 3 → ℝ, (∀ i, 0 < φ i) → φ 0 < π / 4 → φ 1 ≤ φ 0 → φ 2 ≤ φ 1 → φ 0 + φ 1 + φ 2 = π / 2 →
    ∀ ℓ : ℕ → ℝ, G.Solves n φ ℓ → ∃ l : List ExplicitLabel, l.Nodup ∧ l.length = n ∧
      ∑ x ∈ Finset.range n, exp (4 * ℓ x) < (l.map fun a => a.rad φ ^ 2).sum

/-- The discs of every optimal packing of `n` discs with positive radii are discs of the Apollonian gasket. -/
def OptimalInGasket (n : ℕ) : Prop :=
  ∀ (T : Triangle) (P : Packing T n), P.Optimal → (∀ i, 0 < (P.disc i).r) → ∀ i, P.disc i ∈ Gasket T

/-- **The two computations for `n` discs imply that all discs of an optimal packing are gasket discs.** -/
theorem gasket_of_run {n : ℕ} {graphs : List Graph} (hrun : run n (leafOk n graphs) = true)
    (hG : ∀ G ∈ graphs, G.Loses n) : OptimalInGasket n := by
  intro T P hP hr
  obtain ⟨M₀, hM₀⟩ := hP.exists_model hr
  obtain ⟨σ, h10, h21, M, hM⟩ := M₀.exists_sorted
  obtain ⟨f, th, S, hleaf⟩ := run_sound M hrun
  have hadj : ∀ {u v w}, (u, v, w) ∈ th → P.Adj (ren σ (f u)) (ren σ (f v)) := fun h =>
    hM₀ _ _ (hM _ _ (M.adj (S.face h)))
  simp only [leafOk, Bool.or_eq_true] at hleaf
  rcases hleaf with hst | hl
  · -- stacked: all discs are recognised as gasket discs
    have hdisc : ∀ a, 3 ≤ a → a < n + 3 → ∃ i, ren σ (f a) = .inr i := fun a h3 h => by
      obtain ⟨i, hi⟩ := S.disc' h3 h; exact ⟨i, by rw [hi]; rfl⟩
    have hσ : Function.Injective (ren (n := n) σ) := ren_injective (f := σ.symm) (by simp)
    have hgap : P.Gap (ren σ (f 0)) (ren σ (f 1)) (ren σ (f 2)) (ren σ (f 0)).getRight? := by
      rw [S.f0, S.f1, S.f2]
      exact gap_sides _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    have key := fill_sound (P := P) hr (μ := fun a => ren σ (f a)) hadj hdisc
      (fun a ha b hb e => S.inj a ha b hb (hσ e)) n 0 1 2 0 hgap (by omega) (by omega) (by omega) (by omega)
    intro i
    obtain ⟨a, b, c, h, hb⟩ := S.reached i
    have hlt := (S.lt' h).2.1
    have h3 : 3 ≤ b := by
      by_contra h3
      rw [S.side' (Nat.lt_of_not_le h3)] at hb; exact absurd hb (by simp)
    simp only [stacked, List.all_eq_true, List.any_eq_true, beq_iff] at hst
    obtain ⟨d, hd, rfl⟩ := hst (b - 3) (List.mem_range.2 (by omega))
    obtain ⟨j, hj, hmem⟩ := key _ hd
    simp only [show b - 3 + 3 = b by omega, hb] at hj
    obtain rfl : i = j := Sum.inr_injective hj
    exact hmem
  · -- not stacked: `n` gasket discs are better
    exfalso
    simp only [List.any_eq_true, Bool.and_eq_true] at hl
    obtain ⟨G, hGm, hGn, hGc⟩ := hl
    replace hGn := sameList_sound sameNode_sound _ _ hGn
    have hsol := S.solves hr (fun i => Disc.radius_le_one (P.inside i)) hGn hGc
    have hsum : T.phi (σ 0) + T.phi (σ 1) + T.phi (σ 2) = π / 2 := by
      have h1 := Statement.arctan_sum T
      have h2 := Equiv.sum_comp σ T.phi
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at h2
      rw [h2]; exact h1
    obtain ⟨l, hnod, hlen, hlt⟩ := hG G hGm _ (fun i => T.phi_pos (σ i)) (T.phi_lt (σ 0)) h10 h21 hsum _ hsol
    obtain ⟨Q, -, hQ⟩ := ExplicitLabel.exists_packing_of_nodup T (l.map (ExplicitLabel.ren σ))
      (hnod.map (ExplicitLabel.ren_injective σ)) (by rw [List.length_map, hlen])
    have hPQ := hP Q
    rw [hQ, List.map_map] at hPQ
    have e1 : (l.map ((fun a => a.radius T ^ 2) ∘ ExplicitLabel.ren σ)) = l.map fun a => a.rad (fun s => T.phi (σ s)) ^ 2 :=
      List.map_congr_left fun a _ => by simp only [Function.comp, ExplicitLabel.radius_ren]
    -- the area of `P` in terms of the labels
    have e2 : P.area = ∑ x ∈ Finset.range n, exp (4 * label (fun i => (P.disc i).r) f th x) := by
      have h : ∀ x : Fin n, ∃ i, f (x + 3) = .inr i := fun x => S.disc x x.2
      choose g hg using h
      have hinj : Function.Injective g := fun a b e => by
        have := S.inj (a + 3) (by omega) (b + 3) (by omega) (by rw [hg, hg, e])
        exact Fin.ext (by omega)
      rw [← Fin.sum_univ_eq_sum_range (fun x => exp (4 * label (fun i => (P.disc i).r) f th x)) n, Packing.area,
        ← Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [State.label_disc x.2, hg]
      simp only [Equiv.ofBijective_apply, rad]
      rw [show 4 * (log (P.disc (g x)).r / 2) = 2 * log (P.disc (g x)).r by ring, two_mul, exp_add,
        exp_log (hr _), sq]
    rw [e1, e2] at hPQ
    exact absurd hlt (not_lt.2 hPQ)

/-! ### The greedy packing -/

section Greedy

variable {T : Triangle} {D : ℕ → Disc}

/-- If the first `k` discs of a greedy sequence are gasket discs, the next one has positive radius, because the
gasket is infinite. -/
lemma GreedySeq.r_pos_of_gasket (hD : GreedySeq T D) {k : ℕ} (h : ∀ j < k, D j ∈ Gasket T) : 0 < (D k).r := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ j < k, (GasketLabel.chain 0 m).disc T ≠ D j := by
    by_contra hcon
    push Not at hcon
    choose g hg hgD using hcon
    obtain ⟨a, -, b, -, hab, hgab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (k + 1)) (t := Finset.range k) (f := g) (by simp) (fun a _ => by simpa using hg a)
    have := GasketLabel.disc_injective T ((hgD a).trans ((congrArg D hgab).trans (hgD b).symm))
    simp only [GasketLabel.chain.injEq, true_and] at this
    exact hab this
  have hE : (GasketLabel.chain 0 m).disc T ∈ Gasket T := ⟨_, rfl⟩
  refine (Gasket.r_pos hE).trans_le (hD.largest k _ (Gasket.r_pos hE).le (Gasket.inside hE) fun j hj => ?_)
  exact (Gasket.eq_or_noOverlap hE (h j hj)).resolve_left (hm j hj)

/-- **If the discs of optimal packings are gasket discs, the greedy packing is optimal.** -/
theorem greedy_optimal {N : ℕ} (h : ∀ m ≤ N, OptimalInGasket m) (hD : GreedySeq T D) : ∀ n ≤ N,
    (∀ P : Packing T n, P.area ≤ ∑ k ∈ Finset.range n, (D k).r ^ 2) ∧ ∀ j < n, D j ∈ Gasket T
  | 0, _ => ⟨fun P => by simp [Packing.area], by simp⟩
  | n + 1, hn => by
    obtain ⟨ih, hG⟩ := greedy_optimal h hD n (by omega)
    have hbound : ∀ P : Packing T (n + 1), P.area ≤ ∑ k ∈ Finset.range (n + 1), (D k).r ^ 2 := by
      intro P
      obtain ⟨Q, hQ⟩ := Packing.exists_optimal T (n + 1)
      refine (hQ P).trans ?_
      by_cases hr : ∀ i, 0 < (Q.disc i).r
      · exact hD.area_le_of_gasket (fun j hj => hG j (by omega)) Q (h _ hn T Q hQ hr)
      · push Not at hr
        obtain ⟨i, hi⟩ := hr
        have h0 : (Q.disc i).r = 0 := le_antisymm hi (Q.radius_nonneg i)
        rw [Q.area_erase i, h0, Finset.sum_range_succ]
        have := ih (Q.erase i)
        have := sq_nonneg (D n).r
        linarith
    refine ⟨hbound, ?_⟩
    have hopt : (hD.packing (n + 1)).Optimal := fun P => by rw [hD.packing_area]; exact hbound P
    have hr : ∀ i, 0 < ((hD.packing (n + 1)).disc i).r := by
      intro i
      rcases Nat.lt_succ_iff_lt_or_eq.1 i.2 with hi | hi
      · exact Gasket.r_pos (hG i hi)
      · exact hD.r_pos_of_gasket fun j hj => hG j (by omega)
    exact fun j hj => h _ hn T _ hopt hr ⟨j, hj⟩

end Greedy

end Malfatti
