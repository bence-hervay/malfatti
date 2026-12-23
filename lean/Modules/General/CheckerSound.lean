import Modules.General.CellSound

/-!
# The checker is correct

`check_sound`: if `check G n t` evaluates to `true`, packings with contact graph `G` lose against explicit gasket discs,
for every triangle. The cells of the bisection tree cover the triangle of shapes, and in each cell `cell_sound` applies.
-/

namespace Malfatti.Cert

open Real

/-- The angle at corner `X` of the shape `s`, as a real number. -/
def Shape.coord (s : Shape) (X : ℕ) : ℝ := s.at X

/-- The shape lies in the triangle of all shapes. -/
def Shape.Fine (s : Shape) : Prop :=
  (3145728 ≤ s.1 ∧ s.1 ≤ 6291456) ∧ (3145728 ≤ s.2.1 ∧ s.2.1 ≤ 6291456) ∧ s.2.2 ≤ 6291456

lemma Shape.Fine.mid {a b : Shape} (ha : a.Fine) (hb : b.Fine) : (mid a b).Fine := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  have e : Cert.mid (a0, a1, a2) (b0, b1, b2) = ((a0 + b0) / 2, (a1 + b1) / 2, (a2 + b2) / 2) := rfl
  simp only [Fine] at ha hb
  rw [e]; simp only [Fine]; omega

lemma mid_coord {a b : Shape} (h : midOk a b = true) {X : ℕ} (hX : X < 3) :
    2 * (mid a b).coord X = a.coord X + b.coord X := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  have h' : (Nat.beq ((a0 + b0) % 2) 0 && (Nat.beq ((a1 + b1) % 2) 0 && Nat.beq ((a2 + b2) % 2) 0)) = true := h
  simp only [Bool.and_eq_true, beq_iff] at h'
  have e : mid (a0, a1, a2) (b0, b1, b2) = ((a0 + b0) / 2, (a1 + b1) / 2, (a2 + b2) / 2) := rfl
  have key : 2 * (mid (a0, a1, a2) (b0, b1, b2)).at X = Shape.at (a0, a1, a2) X + Shape.at (b0, b1, b2) X := by
    rw [e]; interval_cases X
    · change 2 * ((a0 + b0) / 2) = a0 + b0; omega
    · change 2 * ((a1 + b1) / 2) = a1 + b1; omega
    · change 2 * ((a2 + b2) / 2) = a2 + b2; omega
  unfold Shape.coord; exact_mod_cast key

/-- The triangle with angles `φ` has its shape in the triangle with vertices `a`, `b`, `c`. -/
def Inside (φ : Fin 3 → ℝ) (a b c : Shape) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    ∀ X < 3, 25165824 / π * ang3 φ X = u * a.coord X + v * b.coord X + w * c.coord X

/-- Bisection of the edge `b c`. -/
lemma Inside.split {φ : Fin 3 → ℝ} {a b c : Shape} (h : Inside φ a b c) (hm : midOk b c = true) :
    Inside φ a b (mid b c) ∨ Inside φ a (mid b c) c := by
  obtain ⟨u, v, w, hu, hv, hw, hs, h⟩ := h
  rcases le_total w v with hvw | hvw
  · refine .inl ⟨u, v - w, 2 * w, hu, by linarith, by linarith, by linarith, fun X hX => ?_⟩
    rw [h X hX]; linear_combination -w * mid_coord hm hX
  · refine .inr ⟨u, 2 * v, w - v, hu, by linarith, by linarith, by linarith, fun X hX => ?_⟩
    rw [h X hX]; linear_combination -v * mid_coord hm hX

lemma Inside.rotate {φ : Fin 3 → ℝ} {a b c : Shape} : Inside φ a b c → Inside φ b c a := by
  rintro ⟨u, v, w, hu, hv, hw, hs, h⟩
  exact ⟨v, w, u, hv, hw, hu, by linarith, fun X hX => by rw [h X hX]; ring⟩

lemma Inside.swap {φ : Fin 3 → ℝ} {a b c : Shape} : Inside φ a b c → Inside φ b a c := by
  rintro ⟨u, v, w, hu, hv, hw, hs, h⟩
  exact ⟨v, u, w, hv, hu, hw, by linarith, fun X hX => by rw [h X hX]; ring⟩

section
variable {G : Graph} {n N : ℕ} {φ : Fin 3 → ℝ} {ℓ : ℕ → ℝ}

/-- **The bisection tree**: the shape lies in one of the cells. -/
theorem tree_sound (hG : Graph.Fine G n N) (hpos : ∀ X < 3, 0 < ang3 φ X) (hlt : ∀ X < 3, ang3 φ X < π / 4)
    (hℓ : G.Solves n φ ℓ) : ∀ (t : Tree) (a b c : Shape), a.Fine → b.Fine → c.Fine → Inside φ a b c →
      treeOk G n t a b c = true → ∃ l : List ExplicitLabel, l.Nodup ∧ l.length = n ∧
        ∑ x ∈ Finset.range n, exp (4 * ℓ x) < (l.map fun a => a.rad φ ^ 2).sum
  | .leaf cell, a, b, c, ha, hb, hc, ⟨u, v, w, hu, hv, hw, hs, h⟩, ht => by
    have hfine : ∀ k < 3, (pick a b c k).Fine := fun k hk => by
      interval_cases k
      · exact ha
      · exact hb
      · exact hc
    refine cell_sound (w := fun k => pick u v w k) hG ⟨⟨fun k => ?_, hs⟩, fun X hX => h X hX, fun k hk X hX => ?_,
      fun k hk X hX => ?_, hpos, hlt⟩ ht hℓ
    · rcases k with _ | _ | k
      exacts [hu, hv, hw]
    · obtain ⟨h0, h1, h2⟩ := hfine k hk
      interval_cases X
      exacts [h0.2, h1.2, h2]
    · obtain ⟨h0, h1, h2⟩ := hfine k hk
      interval_cases X
      exacts [h0.1, h1.1]
  | .split 0 l r, a, b, c, ha, hb, hc, h, ht => by
    simp only [treeOk, Bool.and_eq_true] at ht
    rcases h.split ht.1 with h | h
    · exact tree_sound hG hpos hlt hℓ l _ _ _ ha hb (hb.mid hc) h ht.2.1
    · exact tree_sound hG hpos hlt hℓ r _ _ _ ha (hb.mid hc) hc h ht.2.2
  | .split 1 l r, a, b, c, ha, hb, hc, h, ht => by
    simp only [treeOk, Bool.and_eq_true] at ht
    rcases h.swap.split ht.1 with h | h
    · exact tree_sound hG hpos hlt hℓ l _ _ _ ha hb (ha.mid hc) h.swap ht.2.1
    · exact tree_sound hG hpos hlt hℓ r _ _ _ (ha.mid hc) hb hc h.swap ht.2.2
  | .split (e + 2) l r, a, b, c, ha, hb, hc, h, ht => by
    simp only [treeOk, Bool.and_eq_true] at ht
    rcases h.rotate.rotate.split ht.1 with h | h
    · exact tree_sound hG hpos hlt hℓ l _ _ _ ha (ha.mid hb) hc h.rotate ht.2.1
    · exact tree_sound hG hpos hlt hℓ r _ _ _ (ha.mid hb) hb hc h.rotate ht.2.2

/-- The shapes with `φ 0 ≥ φ 1 ≥ φ 2`. -/
lemma inside_all (h0 : φ 0 < π / 4) (h10 : φ 1 ≤ φ 0) (h21 : φ 2 ≤ φ 1)
    (hs : φ 0 + φ 1 + φ 2 = π / 2) :
    Inside φ (4194304, 4194304, 4194304) (6291456, 6291456, 0) (6291456, 3145728, 3145728) := by
  have hp := pi_pos
  refine ⟨12 / π * (π / 4 - φ 0), 4 / π * (φ 1 - φ 2), 8 / π * (φ 0 - φ 1), by
    exact mul_nonneg (by positivity) (by linarith), mul_nonneg (by positivity) (by linarith),
    mul_nonneg (by positivity) (by linarith), ?_, fun X hX => ?_⟩
  · field_simp; linear_combination (-16) * hs
  · have e0 : φ 2 = π / 2 - φ 0 - φ 1 := by linarith
    interval_cases X
    · change 25165824 / π * φ 0 = _ * ((4194304 : ℕ) : ℝ) + _ * ((6291456 : ℕ) : ℝ) + _ * ((6291456 : ℕ) : ℝ)
      rw [e0]; push_cast; field_simp; ring
    · change 25165824 / π * φ 1 = _ * ((4194304 : ℕ) : ℝ) + _ * ((6291456 : ℕ) : ℝ) + _ * ((3145728 : ℕ) : ℝ)
      rw [e0]; push_cast; field_simp; ring
    · change 25165824 / π * φ 2 = _ * ((4194304 : ℕ) : ℝ) + _ * ((0 : ℕ) : ℝ) + _ * ((3145728 : ℕ) : ℝ)
      rw [e0]; push_cast; field_simp; ring

/-- **The checker is correct.** -/
theorem check_sound {t : Tree} (h : check G n t = true) : G.Loses n := by
  intro φ hpos h0 h10 h21 hs ℓ hℓ
  rw [check, Bool.and_eq_true] at h
  have hpos' : ∀ X < 3, 0 < ang3 φ X := fun X hX => by rw [show X = ((⟨X, hX⟩ : Fin 3) : ℕ) from rfl, ang3_val]; exact hpos _
  have hlt : ∀ X < 3, ang3 φ X < π / 4 := fun X hX => by
    interval_cases X
    · exact h0
    · exact lt_of_le_of_lt h10 h0
    · exact lt_of_le_of_lt (h21.trans h10) h0
  exact tree_sound (graphOk_sound h.1) hpos' hlt hℓ t _ _ _ (by norm_num [Shape.Fine]) (by norm_num [Shape.Fine])
    (by norm_num [Shape.Fine]) (inside_all h0 h10 h21 hs) h.2

lemma nil : ∀ G ∈ ([] : List Graph), G.Loses n := fun _ h => absurd h List.not_mem_nil

/-- Put certificates together. -/
lemma cons {t : Tree} {l : List Graph} (h : check G n t = true) (hl : ∀ G ∈ l, G.Loses n) : ∀ G' ∈ G :: l, G'.Loses n :=
  List.forall_mem_cons.2 ⟨check_sound h, hl⟩

end

end Malfatti.Cert
