import Modules.Cores.ShapeSound

/-!
# The walk over the cells

Fix a shape `(p, q)`. If `go` returns `true`, the shape is in a cell of the table that was won. The proof does not depend on how discs are stored: `ok` and `win` are any checks with the right meaning (`hok`, `hwin`).
-/

namespace Malfatti

namespace Cores

namespace Check

/-- The shape `(p, q)` is the mean of the corners with weights `w`. -/
structure In (p q : ℝ) (a₀ a₁ a₂ : Param) (w : Fin 3 → ℝ) : Prop where
  weight : IsWeight w
  hp : p = mix w ![a₀.P, a₁.P, a₂.P]
  hq : q = mix w ![a₀.Q, a₁.Q, a₂.Q]

variable {p q : ℝ} {Low : ℕ → ℝ → Prop} {a₀ a₁ a₂ m : Param}

/-- The bounds in the cell are right for the shape. `Low N x`: greedy with `N` discs has at least the value `x`. -/
def CellFine (p q : ℝ) (Low : ℕ → ℝ → Prop) (c : Cell) (a₀ a₁ a₂ : Param) : Prop :=
  c.a₀ = a₀ ∧ c.a₁ = a₁ ∧ c.a₂ = a₂ ∧ ∀ w, In p q a₀ a₁ a₂ w → ∀ N, ∀ l ∈ c.low.getD N [], Low N (mix w (l.real (2 ^ 40)))

/-- `m` is the middle of `a` and `b`. -/
def Mid (m a b : Param) : Prop := 2 * m.P = a.P + b.P ∧ 2 * m.Q = a.Q + b.Q

/-- The table is right for the shape. -/
def Fine (p q : ℝ) (Low : ℕ → ℝ → Prop) : Table → Param → Param → Param → Prop
  | .out, a₀, a₁, a₂ => ∀ w, ¬ In p q a₀ a₁ a₂ w
  | .stop c, a₀, a₁, a₂ => CellFine p q Low c a₀ a₁ a₂
  | .split c e m l r, a₀, a₁, a₂ => CellFine p q Low c a₀ a₁ a₂ ∧
    match e with
    | 0 => Mid m a₀ a₁ ∧ Fine p q Low l a₀ m a₂ ∧ Fine p q Low r m a₁ a₂
    | 1 => Mid m a₁ a₂ ∧ Fine p q Low l a₁ m a₀ ∧ Fine p q Low r m a₂ a₀
    | 2 => Mid m a₂ a₀ ∧ Fine p q Low l a₂ m a₁ ∧ Fine p q Low r m a₀ a₁
    | _ => Mid m a₀ a₁ ∧ a₁ = a₂ ∧ Fine p q Low l a₀ m m ∧ Fine p q Low r m a₁ a₁

/-- A shape in a cell is in one of the two halves. -/
lemma In.halves (hm : Mid m a₀ a₁) {w : Fin 3 → ℝ} (h : In p q a₀ a₁ a₂ w) : (∃ v, In p q a₀ m a₂ v) ∨ ∃ v, In p q m a₁ a₂ v := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  obtain ⟨m1, m2⟩ := hm
  have hm1 : m.P = (a₀.P + a₁.P) / 2 := by linarith
  have hm2 : m.Q = (a₀.Q + a₁.Q) / 2 := by linarith
  simp only [mix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2 h3
  rcases le_total (w 1) (w 0) with h | h
  · refine .inl ⟨![w 0 - w 1, 2 * w 1, w 2], ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
    · fin_cases i
      · simpa using h
      · simpa using h0 1
      · simpa using h0 2
    · simp; linarith
    · rw [h2, hm1]; simp [mix]; ring
    · rw [h3, hm2]; simp [mix]; ring
  · refine .inr ⟨![2 * w 0, w 1 - w 0, w 2], ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
    · fin_cases i
      · simpa using h0 0
      · simpa using h
      · simpa using h0 2
    · simp; linarith
    · rw [h2, hm1]; simp [mix]; ring
    · rw [h3, hm2]; simp [mix]; ring

/-- The corners in another order. -/
lemma In.rotate {w : Fin 3 → ℝ} (h : In p q a₀ a₁ a₂ w) : In p q a₁ a₂ a₀ ![w 1, w 2, w 0] := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  refine ⟨⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i
    exacts [h0 1, h0 2, h0 0]
  · simp; linarith
  · rw [h2]; simp [mix]; ring
  · rw [h3]; simp [mix]; ring

/-- A cell with two equal corners is a segment; its halves are as well. -/
lemma In.halves' (hm : Mid m a₀ a₁) {w : Fin 3 → ℝ} (h : In p q a₀ a₁ a₁ w) : (∃ v, In p q a₀ m m v) ∨ ∃ v, In p q m a₁ a₁ v := by
  have h' : In p q a₀ a₁ a₀ ![w 0, w 1 + w 2, 0] := by
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
    refine ⟨⟨fun i => ?_, ?_⟩, ?_, ?_⟩
    · fin_cases i
      exacts [h0 0, add_nonneg (h0 1) (h0 2), le_rfl]
    · simp; linarith
    · rw [h2]; simp [mix]; ring
    · rw [h3]; simp [mix]; ring
  -- a mean of `x` and `y` in the cell `x, y, y`
  have two : ∀ {x y z : Param} {v : Fin 3 → ℝ}, In p q x y z v → v 2 = 0 → In p q x y y v := fun h hz => by
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
    refine ⟨⟨h0, h1⟩, ?_, ?_⟩
    · rw [h2]; simp [mix, hz]
    · rw [h3]; simp [mix, hz]
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h'
  obtain ⟨m1, m2⟩ := hm
  have hm1 : m.P = (a₀.P + a₁.P) / 2 := by linarith
  have hm2 : m.Q = (a₀.Q + a₁.Q) / 2 := by linarith
  have k0 := h0 0
  have k1 := h0 1
  simp only [mix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 k0 k1
  rcases le_total (w 1 + w 2) (w 0) with h | h
  · refine .inl ⟨_, two (z := a₀) (v := ![w 0 - (w 1 + w 2), 2 * (w 1 + w 2), 0]) ⟨⟨fun i => ?_, ?_⟩, ?_, ?_⟩ rfl⟩
    · fin_cases i
      · simpa using h
      · simpa using k1
      · simp
    · simp; linarith
    · rw [h2, hm1]; simp [mix]; ring
    · rw [h3, hm2]; simp [mix]; ring
  · refine .inr ⟨_, two (z := a₀) (v := ![2 * w 0, w 1 + w 2 - w 0, 0]) ⟨⟨fun i => ?_, ?_⟩, ?_, ?_⟩ rfl⟩
    · fin_cases i
      · simpa using k0
      · simpa using h
      · simp
    · simp; linarith
    · rw [h2, hm1]; simp [mix]; ring
    · rw [h3, hm2]; simp [mix]; ring

variable {σ δ : Type} {eager : Bool} {src : Source σ δ} {ok : Param → δ → Bool} {win : Cell → δ → δ → δ → Bool} {Sh : Param → δ → Prop} {Goal : Prop}

/-- **The walk is right.** `Sh a d`: the discs `d` pass all checks for the shape `a`. -/
theorem go_sound (hok : ∀ a d, ok a d = true → Sh a d)
    (hwin : ∀ c d₀ d₁ d₂, win c d₀ d₁ d₂ = true → Sh c.a₀ d₀ → Sh c.a₁ d₁ → Sh c.a₂ d₂ → CellFine p q Low c c.a₀ c.a₁ c.a₂ → (∃ w, In p q c.a₀ c.a₁ c.a₂ w) → Goal) :
    ∀ (t : Table) (s : σ) (d₀ d₁ d₂ : δ) (a₀ a₁ a₂ : Param), Fine p q Low t a₀ a₁ a₂ → Sh a₀ d₀ → Sh a₁ d₁ → Sh a₂ d₂ →
      go eager src ok win t s d₀ d₁ d₂ = true → (∃ w, In p q a₀ a₁ a₂ w) → Goal := by
  have cell : ∀ c d₀ d₁ d₂ a₀ a₁ a₂, win c d₀ d₁ d₂ = true → CellFine p q Low c a₀ a₁ a₂ → Sh a₀ d₀ → Sh a₁ d₁ → Sh a₂ d₂ → (∃ w, In p q a₀ a₁ a₂ w) → Goal := by
    intro c d₀ d₁ d₂ a₀ a₁ a₂ h hc h0 h1 h2 hw
    obtain ⟨rfl, rfl, rfl, h3⟩ := hc
    exact hwin c d₀ d₁ d₂ h h0 h1 h2 ⟨rfl, rfl, rfl, h3⟩ hw
  intro t
  induction t with
  | out => intro s d₀ d₁ d₂ a₀ a₁ a₂ hf _ _ _ _ ⟨w, hw⟩; exact absurd hw (hf w)
  | stop c => intro s d₀ d₁ d₂ a₀ a₁ a₂ hf h0 h1 h2 h hw; exact cell c d₀ d₁ d₂ a₀ a₁ a₂ h hf h0 h1 h2 hw
  | split c e m l r ihl ihr =>
    intro s d₀ d₁ d₂ a₀ a₁ a₂ hf h0 h1 h2 h hw
    obtain ⟨hc, hf⟩ := hf
    unfold go at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨_, h⟩ | h
    · exact cell c d₀ d₁ d₂ a₀ a₁ a₂ h hc h0 h1 h2 hw
    · match e, hf, h with
      | 0, ⟨hm, hl, hr⟩, h =>
        cases hs : src s m d₀ d₁ with
        | none => rw [hs] at h; exact cell c d₀ d₁ d₂ a₀ a₁ a₂ h hc h0 h1 h2 hw
        | some x =>
          rw [hs] at h
          obtain ⟨d, s₁, s₂⟩ := x
          have h' : (ok m d && (go eager src ok win l s₁ d₀ d d₂ && go eager src ok win r s₂ d d₁ d₂)) = true := h
          simp only [Bool.and_eq_true] at h'
          have hd := hok _ _ h'.1
          obtain ⟨w, hw⟩ := hw
          rcases hw.halves hm with hv | hv
          · exact ihl _ _ _ _ _ _ _ hl h0 hd h2 h'.2.1 hv
          · exact ihr _ _ _ _ _ _ _ hr hd h1 h2 h'.2.2 hv
      | 1, ⟨hm, hl, hr⟩, h =>
        cases hs : src s m d₁ d₂ with
        | none => rw [hs] at h; exact cell c d₀ d₁ d₂ a₀ a₁ a₂ h hc h0 h1 h2 hw
        | some x =>
          rw [hs] at h
          obtain ⟨d, s₁, s₂⟩ := x
          have h' : (ok m d && (go eager src ok win l s₁ d₁ d d₀ && go eager src ok win r s₂ d d₂ d₀)) = true := h
          simp only [Bool.and_eq_true] at h'
          have hd := hok _ _ h'.1
          obtain ⟨w, hw⟩ := hw
          rcases hw.rotate.halves hm with hv | hv
          · exact ihl _ _ _ _ _ _ _ hl h1 hd h0 h'.2.1 hv
          · exact ihr _ _ _ _ _ _ _ hr hd h2 h0 h'.2.2 hv
      | 2, ⟨hm, hl, hr⟩, h =>
        cases hs : src s m d₂ d₀ with
        | none => rw [hs] at h; exact cell c d₀ d₁ d₂ a₀ a₁ a₂ h hc h0 h1 h2 hw
        | some x =>
          rw [hs] at h
          obtain ⟨d, s₁, s₂⟩ := x
          have h' : (ok m d && (go eager src ok win l s₁ d₂ d d₁ && go eager src ok win r s₂ d d₀ d₁)) = true := h
          simp only [Bool.and_eq_true] at h'
          have hd := hok _ _ h'.1
          obtain ⟨w, hw⟩ := hw
          rcases hw.rotate.rotate.halves hm with hv | hv
          · exact ihl _ _ _ _ _ _ _ hl h2 hd h1 h'.2.1 hv
          · exact ihr _ _ _ _ _ _ _ hr hd h0 h1 h'.2.2 hv
      | _ + 3, ⟨hm, h12, hl, hr⟩, h =>
        subst h12
        cases hs : src s m d₀ d₁ with
        | none => rw [hs] at h; exact cell c d₀ d₁ d₂ a₀ a₁ a₁ h hc h0 h1 h2 hw
        | some x =>
          rw [hs] at h
          obtain ⟨d, s₁, s₂⟩ := x
          have h' : (ok m d && (go eager src ok win l s₁ d₀ d d && go eager src ok win r s₂ d d₁ d₁)) = true := h
          simp only [Bool.and_eq_true] at h'
          have hd := hok _ _ h'.1
          obtain ⟨w, hw⟩ := hw
          rcases hw.halves' hm with hv | hv
          · exact ihl _ _ _ _ _ _ _ hl h0 hd hd h'.2.1 hv
          · exact ihr _ _ _ _ _ _ _ hr hd h1 h1 h'.2.2 hv

/-- The walk over all roots. The shape is in one of them. -/
theorem goRoots_sound (hok : ∀ a d, ok a d = true → Sh a d)
    (hwin : ∀ c d₀ d₁ d₂, win c d₀ d₁ d₂ = true → Sh c.a₀ d₀ → Sh c.a₁ d₁ → Sh c.a₂ d₂ → CellFine p q Low c c.a₀ c.a₁ c.a₂ → (∃ w, In p q c.a₀ c.a₁ c.a₂ w) → Goal) :
    ∀ (rs : List Root) (bs : List (Begin σ δ)), goRoots eager src ok win rs bs = true → (∀ r ∈ rs, Fine p q Low r.table r.a₀ r.a₁ r.a₂) → (∃ r ∈ rs, ∃ w, In p q r.a₀ r.a₁ r.a₂ w) → Goal
  | [], _, _, _, ⟨_, h, _⟩ => absurd h (by simp)
  | _ :: _, [], h, _, _ => by simp [goRoots] at h
  | r :: rs, b :: bs, h, hf, ⟨r', hr', hw⟩ => by
    simp only [goRoots, Bool.and_eq_true] at h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact go_sound hok hwin _ _ _ _ _ _ _ _ (hf _ (by simp)) (hok _ _ h0) (hok _ _ h1) (hok _ _ h2) h3 hw
    · exact goRoots_sound hok hwin rs bs h4 (fun r hr => hf r (by simp [hr])) ⟨r', hr', hw⟩

end Check

end Cores

end Malfatti
