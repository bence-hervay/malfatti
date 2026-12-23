import Modules.General.GreedySequence
import Modules.General.GasketLabels
import Modules.General.Gauge
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Stacked packings lie in the gasket, and the exchange argument

**Recognition.** The nodes of a packing `P` are the three sides (`Sum.inl`) and the discs (`Sum.inr`);
`P.Adj` is the touching relation, where two different sides count as touching (`Node` and `Packing.Adj`,
defined in `Modules.General.Gauge`). `P.Gap x y z opp` says that
`x, y, z` is a gap reached from the outer gap (the three sides) by successive insertions: a disc `d` that
touches the three nodes of a gap splits it into three smaller ones. This uses contacts only. The fourth
argument `opp` is the disc on the other side of the gap, if there is one. In the gap `(x, y, d)` made from
`(x, y, z)` it is `z` (`none` if `z` is a side). It is needed because two discs can touch `x`, `y` and `z`,
and the second one is `opp`.

* `Packing.Gap.mem_gasket`: if all radii are positive, every disc inserted in a gap is in `Gasket T`.

The proof follows the gap (`Packing.GapState`). It is the outer gap, or a corner gap between two sides and
a chain disc, or a gap of the tree below a `Triangle.rootGap`. In each case only two discs touch the three
nodes: one is in the gasket, the other is `opp`, or not in the triangle
(`Triangle.rootGap_opposite_not_inside`), or not a disc (it is the side `z`).

**Exchange.** `GreedySeq.area_le_of_gasket`: if the first `n - 1` discs of a greedy sequence and all `n`
discs of a packing are gasket discs, then the packing has at most the greedy area. For `k < n` one of the
`k + 1` largest discs of `P` is not among `D 0, …, D (k - 1)`, so it overlaps none of them, and `D k` is at
least as large. So the `k`-th largest radius of `P` is at most the radius of `D k`.
-/

namespace Malfatti

open Triangle LVec TriGap Variational

/-! ### Discs that touch given nodes -/

namespace Triangle

variable (T : Triangle)

/-- Only the incircle touches the three sides. -/
lemma eq_incircle_of_touches {D : Disc} (h : ∀ k, TouchesSide T D k) : D = incircle := by
  have w0 := sin4_pos (T.pos 0) (T.lt_one 0)
  have w1 := sin4_pos (T.pos 1) (T.lt_one 1)
  have w2 := sin4_pos (T.pos 2) (T.lt_one 2)
  have hr : D.r = 1 := by
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [TouchesSide, dot, Disc.centre] at h0 h1 h2
    refine mul_left_cancel₀ (by linarith : sin4 (T.t 0) + sin4 (T.t 1) + sin4 (T.t 2) ≠ 0) ?_
    linear_combination sin4 (T.t 0) * h0 + sin4 (T.t 1) * h1 + sin4 (T.t 2) * h2
      - D.x * T.weighted_normals_fst - D.y * T.weighted_normals_snd
  rw [T.eq_cornerDisc_of_touches 0 (h _) (h _), hr, T.cornerDisc_one]

/-- A disc that touches the two sides at corner `i` and chain disc `j` is the next chain disc, or `t²`
times its radius is that of chain disc `j`. -/
lemma eq_chainDisc_succ_or {D : Disc} {i : Fin 3} {j : ℕ} (hs : ∀ b, TouchesSide T D (cornerSide i b))
    (h : Touches (T.chainDisc i j) D) :
    D = T.chainDisc i (j + 1) ∨ D = T.cornerDisc i D.r ∧ T.t i ^ 2 * D.r = T.t i ^ (2 * j) := by
  have e := T.eq_cornerDisc_of_touches i (hs false) (hs true)
  have hd := T.cornerDisc_dist_sq_same i (T.t i ^ (2 * j)) D.r
  rw [← e] at hd
  unfold Touches at h
  change (T.t i ^ (2 * j) + D.r) ^ 2 = ((T.cornerDisc i (T.t i ^ (2 * j))).x - D.x) ^ 2
    + ((T.cornerDisc i (T.t i ^ (2 * j))).y - D.y) ^ 2 at h
  rw [← h] at hd
  have hf : (D.r - T.t i ^ 2 * T.t i ^ (2 * j)) * (T.t i ^ 2 * D.r - T.t i ^ (2 * j)) = 0 := by
    linear_combination (-1 / 4 : ℝ) * hd
  rcases mul_eq_zero.1 hf with h1 | h1
  · left
    rw [e, show D.r = T.t i ^ (2 * (j + 1)) by rw [T.chain_r_succ]; linarith]; rfl
  · exact Or.inr ⟨e, by linarith⟩

/-- The second disc touching a side and two consecutive chain discs is not in the triangle: it crosses the
other side at the corner. -/
lemma rootGap_opposite_not_inside (i : Fin 3) (b : Bool) (j : ℕ) {D : Disc} (hD : 0 < D.r)
    (h : ofDisc D = (T.rootGap i b j).opposite) : ¬ D.Inside T := fun hin => by
  have h1 := (ip_ofSide_le_iff _ _ hD).2 (hin (cornerSide i !b))
  have hside : ∀ k, ip (ofSide (T.normal (cornerSide i !b)) 1) (ofDisc (T.chainDisc i k)) = -1 :=
    fun k => by
      rw [ip_ofSide_eq_iff _ _ (T.chainDisc_r_pos i k)]
      show dot _ (T.cornerDisc i (T.t i ^ (2 * k))).centre + T.t i ^ (2 * k) = 1
      rw [T.normal_dot_cornerDisc]; ring
  obtain ⟨e1, e2⟩ := T.normal_other i b
  have f1 := T.along_self i b
  have f2 := T.normal_along i b
  have f3 := T.dot_normal_self (cornerSide i b)
  have ha : dot (T.normal (cornerSide i !b)) (T.normal (cornerSide i b)) = cos4 (T.t i) := by
    simp only [dot] at f2 f3 ⊢; rw [e1, e2]
    linear_combination cos4 (T.t i) * f3 + sin4 (T.t i) * f2
  have ha' : dot (T.normal (cornerSide i !b)) (T.along i b) = sin4 (T.t i) := by
    simp only [dot] at f1 f2 ⊢; rw [e1, e2]
    linear_combination cos4 (T.t i) * f2 + sin4 (T.t i) * f1
  have hz : ip (ofSide (T.normal (cornerSide i !b)) 1) (ofDisc (T.dualDisc i b j))
      = -(4 * T.t i / (1 + T.t i ^ 2)) := by
    rw [ip_ofSide_ofDisc _ _ (T.dualDisc_r_pos i b j), T.dot_dualDisc, ha, ha',
      div_eq_iff (T.dualDisc_r_pos i b j).ne']
    have := (T.one_sub_sq_pos i).ne'
    simp only [dualDisc, dualPos, cos4, sin4, tangentLength]
    field_simp
    ring
  rw [h] at h1
  simp only [opposite, sub_eq_add_neg, ip_add_right, ip_neg_right, rootGap, Matrix.cons_val, hside, hz,
    ip_ofSide_ofSide, ha] at h1
  -- `cos (4 φ) + 4 sin (2 φ) - 1 > 0`
  have ht := T.pos i
  have ht1 := T.lt_one i
  have key : cos4 (T.t i) - 2 + 2 * (4 * T.t i / (1 + T.t i ^ 2)) + 1
      = 8 * T.t i * (1 - T.t i + T.t i ^ 2) / (1 + T.t i ^ 2) ^ 2 := by
    unfold cos4; field_simp; ring
  have : 0 < 8 * T.t i * (1 - T.t i + T.t i ^ 2) / (1 + T.t i ^ 2) ^ 2 :=
    div_pos (mul_pos (by linarith) (by nlinarith)) (by positivity)
  linarith

end Triangle

/-! ### Contacts and gaps of a packing -/

namespace Packing

variable {T : Triangle} {n : ℕ} (P : Packing T n)

/-- `P.Gap x y z opp`: the nodes `x, y, z` bound a gap reached from the outer gap by successive insertions
of discs of `P`, and `opp` is the disc on the other side of it (`none` if there is no such disc). The
order of `x, y, z` does not matter (`swap`, `rotate`). -/
inductive Gap : Node n → Node n → Node n → Option (Fin n) → Prop
  /-- The outer gap: the triangle itself. -/
  | outer : Gap (.inl 0) (.inl 1) (.inl 2) none
  /-- A disc `d` that touches `x, y, z`, and is not the disc on the other side, splits the gap. The part
  between `x`, `y` and `d` has `z` on the other side. -/
  | insert {x y z : Node n} {opp : Option (Fin n)} {d : Fin n} : Gap x y z opp →
      P.Adj x (.inr d) → P.Adj y (.inr d) → P.Adj z (.inr d) → some d ≠ opp →
      Gap x y (.inr d) z.getRight?
  | swap {x y z : Node n} {opp : Option (Fin n)} : Gap x y z opp → Gap y x z opp
  | rotate {x y z : Node n} {opp : Option (Fin n)} : Gap x y z opp → Gap y z x opp

/-- The Lorentz vector of a node. -/
noncomputable def nodeVec : Node n → LVec
  | .inl k => ofSide (T.normal k) 1
  | .inr d => ofDisc (P.disc d)

/-- What a gap reached by insertions looks like in the gasket. -/
inductive GapState (x y z : Node n) (opp : Option (Fin n)) : Prop
  /-- The three sides. -/
  | outer (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (hx : x = .inl a) (hy : y = .inl b) (hz : z = .inl c)
  /-- The two sides at corner `i` and chain disc `j`; the disc on the other side is chain disc `j - 1`. -/
  | corner (i : Fin 3) (j : ℕ) (c : Fin n) (b : Bool) (hc : P.disc c = T.chainDisc i j)
      (hopp : ∀ m, j = m + 1 → ∃ e, opp = some e ∧ P.disc e = T.chainDisc i m)
      (h : (x = .inl (cornerSide i b) ∧ y = .inl (cornerSide i !b) ∧ z = .inr c) ∨
        (y = .inl (cornerSide i b) ∧ z = .inl (cornerSide i !b) ∧ x = .inr c) ∨
        (z = .inl (cornerSide i b) ∧ x = .inl (cornerSide i !b) ∧ y = .inr c))
  /-- A gap `G` below a root gap, with nodes `x, y, z` in some order; if the second vector touching them is
  a disc in the triangle, it is the disc on the other side. -/
  | tree (i : Fin 3) (b : Bool) (j : ℕ) (p : List (Fin 3)) (k l m : Fin 3)
      (hkl : k ≠ l) (hlm : l ≠ m) (hkm : k ≠ m)
      (hx : P.nodeVec x = ((T.rootGap i b j).below p).v k)
      (hy : P.nodeVec y = ((T.rootGap i b j).below p).v l)
      (hz : P.nodeVec z = ((T.rootGap i b j).below p).v m)
      (hopp : ∀ D : Disc, 0 < D.r → D.Inside T → ofDisc D = ((T.rootGap i b j).below p).opposite →
        ∃ e, opp = some e ∧ P.disc e = D)

variable {P}

lemma GapState.swap {x y z : Node n} {opp : Option (Fin n)} (h : P.GapState x y z opp) :
    P.GapState y x z opp := by
  cases h with
  | outer a b c hab hbc hac hx hy hz => exact .outer b a c hab.symm hac hbc hy hx hz
  | corner i j c b hc hopp h =>
    refine .corner i j c (!b) hc hopp ?_
    rw [Bool.not_not]; tauto
  | tree i b j p k l m hkl hlm hkm hx hy hz hopp =>
    exact .tree i b j p l k m hkl.symm hkm hlm hy hx hz hopp

lemma GapState.rotate {x y z : Node n} {opp : Option (Fin n)} (h : P.GapState x y z opp) :
    P.GapState y z x opp := by
  cases h with
  | outer a b c hab hbc hac hx hy hz => exact .outer b c a hbc hac.symm hab.symm hy hz hx
  | corner i j c b hc hopp h => exact .corner i j c b hc hopp (by tauto)
  | tree i b j p k l m hkl hlm hkm hx hy hz hopp =>
    exact .tree i b j p l m k hlm hkm.symm hkl.symm hy hz hx hopp

/-- In a packing with positive radii, different indices have different discs. -/
lemma disc_ne (hr : ∀ d, 0 < (P.disc d).r) {d e : Fin n} (h : d ≠ e) : P.disc d ≠ P.disc e := fun he => by
  have := P.noOverlap h
  simp only [he] at this
  exact Disc.not_noOverlap_self (hr e) this

lemma nodeVec_touch (hr : ∀ d, 0 < (P.disc d).r) {x : Node n} {d : Fin n}
    (h : P.Adj x (.inr d)) : ip (ofDisc (P.disc d)) (P.nodeVec x) = -1 := by
  rw [ip_comm]
  match x with
  | .inl k => exact (ip_ofSide_eq_iff _ _ (hr d)).2 h
  | .inr e => exact (ip_ofDisc_eq_iff (hr e) (hr d)).2 h.2

/-- An insertion in a corner gap makes two gaps between a side and the chain discs `j` and `j + 1`. They
are root gaps, and no disc of the triangle can be on their other side. -/
lemma GapState.root {i : Fin 3} {j : ℕ} {c d : Fin n} (b : Bool) (hc : P.disc c = T.chainDisc i j)
    (hd : P.disc d = T.chainDisc i (j + 1)) :
    P.GapState (.inl (cornerSide i b)) (.inr c) (.inr d) none :=
  .tree i b j [] 0 1 2 (by decide) (by decide) (by decide) rfl
    (by show ofDisc (P.disc c) = _; rw [hc]; rfl) (by show ofDisc (P.disc d) = _; rw [hd]; rfl)
    fun _ hD hin h => absurd hin (T.rootGap_opposite_not_inside i b j hD h)

/-- **One insertion.** The new disc is in the gasket, and the gap `(x, y, d)` is again of one of the three
kinds. -/
lemma GapState.insert (hr : ∀ d, 0 < (P.disc d).r) {x y z : Node n} {opp : Option (Fin n)}
    {d : Fin n} (h : P.GapState x y z opp) (hx : P.Adj x (.inr d)) (hy : P.Adj y (.inr d))
    (hz : P.Adj z (.inr d)) (hd : some d ≠ opp) :
    P.disc d ∈ Gasket T ∧ P.GapState x y (.inr d) z.getRight? := by
  -- the disc on the other side of the gap is not `d`
  have hne : ∀ {D : Disc}, (∃ e, opp = some e ∧ P.disc e = D) → P.disc d ≠ D := by
    rintro D ⟨e, rfl, rfl⟩
    exact disc_ne hr fun hde => hd (by rw [hde])
  cases h with
  | outer a b c hab hbc hac hxa hyb hzc =>
    subst hxa hyb hzc
    have h3 : ∀ k, k = a ∨ k = b ∨ k = c := by
      clear hx hy hz; revert a b c; decide
    have hinc : P.disc d = incircle := T.eq_incircle_of_touches fun k => by
      rcases h3 k with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    refine ⟨⟨.incircle, hinc.symm⟩, ?_⟩
    obtain ⟨β, h1, h2⟩ : ∃ β, a = cornerSide c β ∧ b = cornerSide c !β := by
      clear hx hy hz h3; revert a b c; decide
    exact .corner c 0 d β (by rw [hinc, T.chainDisc_zero]) (fun m hm => absurd hm (by omega))
      (Or.inl ⟨by rw [h1], by rw [h2], rfl⟩)
  | corner i j c b hc hopp h =>
    -- the new disc touches both sides at the corner and chain disc `j`
    have hall : (∀ β, TouchesSide T (P.disc d) (cornerSide i β)) ∧
        Touches (T.chainDisc i j) (P.disc d) := by
      have two : ∀ {β : Bool}, TouchesSide T (P.disc d) (cornerSide i β) →
          TouchesSide T (P.disc d) (cornerSide i !β) → ∀ β, TouchesSide T (P.disc d) (cornerSide i β) :=
        fun {β} h1 h2 γ => by cases β <;> cases γ <;> assumption
      rw [← hc]
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨two hx hy, hz.2⟩
      · exact ⟨two hy hz, hx.2⟩
      · exact ⟨two hz hx, hy.2⟩
    have hnext : P.disc d = T.chainDisc i (j + 1) := by
      rcases T.eq_chainDisc_succ_or hall.1 hall.2 with h1 | ⟨h1, h2⟩
      · exact h1
      · exfalso
        cases j with
        | zero =>
          -- radius `1 / t² > 1`
          have h3 := Disc.radius_le_one (P.inside d)
          have h4 := T.one_sub_sq_pos i
          have h5 := hr d
          simp only [Nat.mul_zero, pow_zero] at h2
          nlinarith
        | succ m =>
          have h3 : (P.disc d).r = T.t i ^ (2 * m) := by
            rw [T.chain_r_succ] at h2
            exact mul_left_cancel₀ (pow_pos (T.pos i) 2).ne' h2
          exact hne (hopp m rfl) (by rw [h1, h3]; rfl)
    refine ⟨⟨.chain i j, hnext.symm⟩, ?_⟩
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine .corner i (j + 1) d b hnext (fun m hm => ⟨c, rfl, ?_⟩) (Or.inl ⟨rfl, rfl, rfl⟩)
      rw [hc, Nat.succ_injective hm]
    · exact (GapState.root b hc hnext).swap
    · exact GapState.root (!b) hc hnext
  | tree i b j p k l m hkl hlm hkm hxk hyl hzm hopp =>
    have hG := (T.rootGap_valid i b j).below p
    have hchild : ofDisc (P.disc d) = ((T.rootGap i b j).below p).child := by
      have h3 : ∀ q, q = k ∨ q = l ∨ q = m := by clear hxk hyl hzm; revert k l m; decide
      refine (hG.eq_child_or_opposite (ip_ofDisc_self (hr d)) fun q => ?_).resolve_right fun ho =>
        hne (hopp _ (hr d) (P.inside d) ho) rfl
      rcases h3 q with rfl | rfl | rfl
      · rw [← hxk]; exact nodeVec_touch hr hx
      · rw [← hyl]; exact nodeVec_touch hr hy
      · rw [← hzm]; exact nodeVec_touch hr hz
    refine ⟨⟨.gap i b j p, ?_⟩, ?_⟩
    · show toDisc _ = _
      rw [← hchild, toDisc_ofDisc (hr d)]
    · refine .tree i b j (p ++ [m]) k l m hkl hlm hkm ?_ ?_ ?_ ?_ <;> rw [below_concat]
      · rw [sub_v_of_ne _ hkm]; exact hxk
      · rw [sub_v_of_ne _ hlm]; exact hyl
      · rw [sub_v_self]; exact hchild
      · -- the second vector is the node `z` that was replaced
        intro D hD _ hDo
        rw [opposite_sub, ← hzm] at hDo
        match z with
        | .inl s =>
          have h2 : 1 / D.r = 0 := congrFun hDo 2
          exact absurd h2 (one_div_pos.2 hD).ne'
        | .inr e => exact ⟨e, rfl, (ofDisc_injective hD (hr e) hDo).symm⟩

lemma Gap.state (hr : ∀ d, 0 < (P.disc d).r) {x y z : Node n} {opp : Option (Fin n)}
    (h : P.Gap x y z opp) : P.GapState x y z opp := by
  induction h with
  | outer => exact .outer 0 1 2 (by decide) (by decide) (by decide) rfl rfl rfl
  | insert _ hx hy hz hd ih => exact (ih.insert hr hx hy hz hd).2
  | swap _ ih => exact ih.swap
  | rotate _ ih => exact ih.rotate

/-- **Recognition.** In a packing with positive radii, let the nodes `x, y, z` bound a gap reached by
successive insertions, with the disc `opp` on the other side. A disc that touches `x`, `y` and `z` and is
not `opp` is a disc of the gasket. -/
theorem Gap.mem_gasket (hr : ∀ d, 0 < (P.disc d).r) {x y z : Node n} {opp : Option (Fin n)}
    {d : Fin n} (h : P.Gap x y z opp) (hx : P.Adj x (.inr d)) (hy : P.Adj y (.inr d))
    (hz : P.Adj z (.inr d)) (hd : some d ≠ opp) : P.disc d ∈ Gasket T :=
  ((h.state hr).insert hr hx hy hz hd).1

end Packing

/-! ### The exchange argument -/

namespace GreedySeq

variable {T : Triangle} {D : ℕ → Disc}

/-- The first `n` discs of a greedy sequence form a packing. -/
def packing (hD : GreedySeq T D) (n : ℕ) : Packing T n where
  disc k := D k
  radius_nonneg k := hD.radius_nonneg k
  inside k := hD.inside k
  noOverlap k l hkl := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with h | h
    · exact (hD.noOverlap l k h).symm
    · exact hD.noOverlap k l h

lemma packing_area (hD : GreedySeq T D) (n : ℕ) :
    (hD.packing n).area = ∑ k ∈ Finset.range n, (D k).r ^ 2 :=
  Fin.sum_univ_eq_sum_range (fun k => (D k).r ^ 2) n

/-- **Exchange.** Let the first `n - 1` discs of a greedy sequence be gasket discs. Then no packing of `n`
gasket discs has larger area than the first `n` greedy discs. -/
theorem area_le_of_gasket (hD : GreedySeq T D) {n : ℕ} (hG : ∀ j, j + 1 < n → D j ∈ Gasket T)
    (P : Packing T n) (hP : ∀ k, P.disc k ∈ Gasket T) :
    P.area ≤ ∑ k ∈ Finset.range n, (D k).r ^ 2 := by
  -- list the discs of `P` by decreasing radius
  let σ := Tuple.sort fun k => -(P.disc k).r
  have hσ : ∀ {k l : Fin n}, k ≤ l → (P.disc (σ l)).r ≤ (P.disc (σ k)).r := fun {k l} hkl =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (fun k => -(P.disc k).r) hkl)
  have key : ∀ k : Fin n, (P.disc (σ k)).r ≤ (D k).r := fun k => by
    -- one of the `k + 1` largest discs is not among the first `k` greedy discs
    obtain ⟨m, hmk, hm⟩ : ∃ m ≤ k, ∀ j < (k : ℕ), P.disc (σ m) ≠ D j := by
      by_contra hcon
      push Not at hcon
      choose! g hg hgD using hcon
      obtain ⟨a, ha, b, hb, hab, hgab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.Iic k) (t := Finset.range k) (f := g) (by simp)
        (fun a ha => by simpa using hg a (by simpa using ha))
      refine Packing.disc_ne (P := P) (fun d => Gasket.r_pos (hP d)) (σ.injective.ne hab) ?_
      rw [hgD a (by simpa using ha), hgD b (by simpa using hb), hgab]
    refine (hσ hmk).trans (hD.largest k _ (P.radius_nonneg _) (P.inside _) fun j hj => ?_)
    exact (Gasket.eq_or_noOverlap (hP _) (hG j (by omega))).resolve_left (hm j hj)
  rw [← Fin.sum_univ_eq_sum_range (fun k => (D k).r ^ 2) n]
  calc P.area = ∑ k, (P.disc (σ k)).r ^ 2 := (Equiv.sum_comp σ fun k => (P.disc k).r ^ 2).symm
    _ ≤ ∑ k : Fin n, (D k).r ^ 2 :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (P.radius_nonneg _) (key k) 2

end GreedySeq

end Malfatti
