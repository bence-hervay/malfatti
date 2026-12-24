import Modules.Cores.Packed.Win
import Modules.Cores.Embed

/-!
# All cells of the packed checker

`checkCore_sound`: a core that passes `Packed.checkCore` with the tables of `Check` loses against greedy, for all shapes. The tables and their proof are the same as for the first checker.
-/

namespace Malfatti

namespace Cores

namespace Packed

open Check (Three Tree Fine CellFine In Mid)

variable {p q : ℝ} {Low : ℕ → ℝ → Prop} {n k : ℕ}

/-! ### The tables have bounds for all numbers of discs up to `n` -/

/-- Every cell has bounds for `0, 1, …, n` discs. -/
def Sized (n : ℕ) : Check.Table → Prop
  | .out => True
  | .stop c => c.low.size = n + 1
  | .split c _ _ l r => c.low.size = n + 1 ∧ Sized n l ∧ Sized n r

lemma size_lows (K : Kind) (n : ℕ) (a₀ a₁ a₂ : Param) (ls : List (List (Check.Label × ℕ))) : (Check.lows K n a₀ a₁ a₂ ls).size = n + 1 := by simp [Check.lows]

lemma sized_build (K : Kind) (n : ℕ) : ∀ (t : Check.Plan) (a₀ a₁ a₂ : Param), Sized n (Check.build K n t a₀ a₁ a₂)
  | .stop ls, a₀, a₁, a₂ => by
    rw [Check.build]
    cases Check.empty K a₀ a₁ a₂
    exacts [size_lows _ _ _ _ _ _, trivial]
  | .split ls e l r, a₀, a₁, a₂ => by
    have hl := sized_build K n l
    have hr := sized_build K n r
    have hs := size_lows K n a₀ a₁ a₂ ls
    rw [Check.build]
    cases Check.empty K a₀ a₁ a₂
    swap
    · trivial
    match e with
    | 0 => cases h : Check.middle a₀ a₁ <;> simp only [Bool.cond_false] <;> [exact hs; exact ⟨hs, hl _ _ _, hr _ _ _⟩]
    | 1 => cases h : Check.middle a₁ a₂ <;> simp only [Bool.cond_false] <;> [exact hs; exact ⟨hs, hl _ _ _, hr _ _ _⟩]
    | 2 => cases h : Check.middle a₂ a₀ <;> simp only [Bool.cond_false] <;> [exact hs; exact ⟨hs, hl _ _ _, hr _ _ _⟩]
    | _ + 3 =>
      cases h : Check.middle a₀ a₁ <;> simp only [Bool.cond_false]
      · exact hs
      · cases decide (a₁ = a₂)
        exacts [hs, ⟨hs, hl _ _ _, hr _ _ _⟩]

lemma sized_tables (K : Kind) (n : ℕ) (ps : List Check.Plan) : ∀ r ∈ Check.tables K n ps, Sized n r.table := by
  have key : ∀ (cs : List (Param × Param × Param)) (ps : List Check.Plan), ∀ r ∈ Check.tables.go K n cs ps, Sized n r.table := by
    intro cs
    induction cs with
    | nil => intro ps r hr; simp [Check.tables.go] at hr
    | cons c cs ih =>
      intro ps r hr
      rcases List.mem_cons.1 hr with rfl | hr
      exacts [sized_build K n _ _ _ _, ih _ r hr]
  exact key _ ps

/-! ### The walk -/

variable {sh : Param → ℕ → Shape} {ok : Param → Shape → Bool} {win : Cell → Win → Shape → Shape → Shape → Bool} {Sh : Param → Shape → Prop} {Goal : Prop}

/-- **The walk is right.** `Sh a d`: the shape `d` passes all checks for `a`. -/
theorem walk_sound (hok : ∀ a D, ok a (sh a D) = true → Sh a (sh a D))
    (hwin : ∀ (c : Check.Cell) W d₀ d₁ d₂, win (cell k c) W d₀ d₁ d₂ = true → c.low.size = n + 1 → Sh c.a₀ d₀ → Sh c.a₁ d₁ → Sh c.a₂ d₂ → CellFine p q Low c c.a₀ c.a₁ c.a₂ → (∃ w, In p q c.a₀ c.a₁ c.a₂ w) → Goal) :
    ∀ (t : Check.Table) (s : Cert) (d₀ d₁ d₂ : Shape) (a₀ a₁ a₂ : Param), Fine p q Low t a₀ a₁ a₂ → Sized n t → Sh a₀ d₀ → Sh a₁ d₁ → Sh a₂ d₂ →
      walk sh ok win (table k t) s d₀ d₁ d₂ = true → (∃ w, In p q a₀ a₁ a₂ w) → Goal := by
  have one : ∀ (c : Check.Cell) W d₀ d₁ d₂ a₀ a₁ a₂, win (cell k c) W d₀ d₁ d₂ = true → c.low.size = n + 1 → CellFine p q Low c a₀ a₁ a₂ → Sh a₀ d₀ → Sh a₁ d₁ → Sh a₂ d₂ → (∃ w, In p q a₀ a₁ a₂ w) → Goal := by
    intro c W d₀ d₁ d₂ a₀ a₁ a₂ h hs hc h0 h1 h2 hw
    obtain ⟨rfl, rfl, rfl, h3⟩ := hc
    exact hwin c W d₀ d₁ d₂ h hs h0 h1 h2 ⟨rfl, rfl, rfl, h3⟩ hw
  intro t
  induction t with
  | out => intro s d₀ d₁ d₂ a₀ a₁ a₂ hf _ _ _ _ _ ⟨w, hw⟩; exact absurd hw (hf w)
  | stop c =>
    intro s d₀ d₁ d₂ a₀ a₁ a₂ hf hs h0 h1 h2 h hw
    cases s with
    | none => simp [table, walk] at h
    | win W => exact one c W d₀ d₁ d₂ a₀ a₁ a₂ h hs hf h0 h1 h2 hw
    | cut => simp [table, walk] at h
  | split c e m l r ihl ihr =>
    intro s d₀ d₁ d₂ a₀ a₁ a₂ hf hs h0 h1 h2 h hw
    obtain ⟨hc, hf⟩ := hf
    obtain ⟨hs, hsl, hsr⟩ := hs
    cases s with
    | none => simp [table, walk] at h
    | win W => exact one c W d₀ d₁ d₂ a₀ a₁ a₂ h hs hc h0 h1 h2 hw
    | cut D s s' =>
      match e, hf, h with
      | 0, ⟨hm, hl, hr⟩, h =>
        simp only [table, walk, Bool.and_eq_true] at h
        have hd := hok _ _ h.1
        obtain ⟨w, hw⟩ := hw
        rcases hw.halves hm with hv | hv
        · exact ihl _ _ _ _ _ _ _ hl hsl h0 hd h2 h.2.1 hv
        · exact ihr _ _ _ _ _ _ _ hr hsr hd h1 h2 h.2.2 hv
      | 1, ⟨hm, hl, hr⟩, h =>
        simp only [table, walk, Bool.and_eq_true] at h
        have hd := hok _ _ h.1
        obtain ⟨w, hw⟩ := hw
        rcases hw.rotate.halves hm with hv | hv
        · exact ihl _ _ _ _ _ _ _ hl hsl h1 hd h0 h.2.1 hv
        · exact ihr _ _ _ _ _ _ _ hr hsr hd h2 h0 h.2.2 hv
      | 2, ⟨hm, hl, hr⟩, h =>
        simp only [table, walk, Bool.and_eq_true] at h
        have hd := hok _ _ h.1
        obtain ⟨w, hw⟩ := hw
        rcases hw.rotate.rotate.halves hm with hv | hv
        · exact ihl _ _ _ _ _ _ _ hl hsl h2 hd h1 h.2.1 hv
        · exact ihr _ _ _ _ _ _ _ hr hsr hd h0 h1 h.2.2 hv
      | _ + 3, ⟨hm, h12, hl, hr⟩, h =>
        subst h12
        simp only [table, walk, Bool.and_eq_true] at h
        have hd := hok _ _ h.1
        obtain ⟨w, hw⟩ := hw
        rcases hw.halves' hm with hv | hv
        · exact ihl _ _ _ _ _ _ _ hl hsl h0 hd hd h.2.1 hv
        · exact ihr _ _ _ _ _ _ _ hr hsr hd h1 h1 h.2.2 hv

/-- The walk over all roots. The shape is in one of them. -/
theorem walkRoots_sound (hok : ∀ a D, ok a (sh a D) = true → Sh a (sh a D))
    (hwin : ∀ (c : Check.Cell) W d₀ d₁ d₂, win (cell k c) W d₀ d₁ d₂ = true → c.low.size = n + 1 → Sh c.a₀ d₀ → Sh c.a₁ d₁ → Sh c.a₂ d₂ → CellFine p q Low c c.a₀ c.a₁ c.a₂ → (∃ w, In p q c.a₀ c.a₁ c.a₂ w) → Goal) :
    ∀ (rs : List Check.Root) (bs : List Start), walkRoots sh ok win (rs.map (root k)) bs = true → (∀ r ∈ rs, Fine p q Low r.table r.a₀ r.a₁ r.a₂) → (∀ r ∈ rs, Sized n r.table) →
      (∃ r ∈ rs, ∃ w, In p q r.a₀ r.a₁ r.a₂ w) → Goal
  | [], _, _, _, _, ⟨_, h, _⟩ => absurd h (by simp)
  | _ :: _, [], h, _, _, _ => by simp [walkRoots] at h
  | r :: rs, b :: bs, h, hf, hs, ⟨r', hr', hw⟩ => by
    simp only [List.map_cons, walkRoots, Bool.and_eq_true, root] at h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact walk_sound hok hwin _ _ _ _ _ _ _ _ (hf _ (by simp)) (hs _ (by simp)) (hok _ _ h0) (hok _ _ h1) (hok _ _ h2) h3 hw
    · exact walkRoots_sound hok hwin rs bs h4 (fun r hr => hf r (by simp [hr])) (fun r hr => hs r (by simp [hr])) ⟨r', hr', hw⟩

/-- **What a successful check means**: the core loses against greedy. -/
theorem checkCore_sound {K : Kind} {ps : List Check.Plan} {L : Leaf} {P : Proof} (hk : L.k ≤ n) (h : checkCore K ((Check.tables K n ps).map (root L.k)) L P = true) {R : List ℝ → Prop} {ρ : Check.Label → ℝ} {t : ℕ → ℝ}
    (hM : Check.Model K p q R ρ t) {v : Fin 3 → LVec} {emb : ℝ → ℝ → ℝ → Disc} (hV : Check.View K p q v emb) : ∀ N, L.k ≤ N → N ≤ n → LosesIn v R L N := by
  simp only [checkCore, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hF := fits_sound h1
  have hlow : P.low ≤ 2 ^ 24 := Nat.le_of_ble_eq_true h2
  have hm : P.m ≤ 1024 := Nat.le_of_ble_eq_true h3
  obtain ⟨h5, h6⟩ := Check.tables_sound hM n ps
  refine walkRoots_sound (n := n) (Low := Check.LowOf R) (Sh := fun a d => ∃ D, ShapeDigits K (job L P.F P.m) a D d ∧ ShapeOK K (job L P.F P.m) P.low a D)
    (fun a D h => ⟨D, shape_digits K _ _ _ hF.le hm, ok_sound (shape_digits K _ _ _ hF.le hm) hlow h⟩) (fun c W d₀ d₁ d₂ h hs h₀ h₁ h₂ hc hw => ?_) _ _ h4 h5 (sized_tables K n ps) h6
  obtain ⟨D₀, h₀, h₀'⟩ := h₀
  obtain ⟨D₁, h₁, h₁'⟩ := h₁
  obtain ⟨D₂, h₂, h₂'⟩ := h₂
  obtain ⟨w, hin⟩ := hw
  obtain ⟨-, -, -, hc⟩ := hc
  have hlen : (c.low.toList.drop L.k).length = n + 1 - L.k := by simp [hs]
  have key := win_sound (W := W) hF hm hlow hV (a := ![c.a₀, c.a₁, c.a₂]) (D := ![D₀, D₁, D₂]) (d := ![d₀, d₁, d₂]) (lows := c.low.toList.drop L.k) (Q := R) (w := w) h
    (fun k => by fin_cases k; exacts [h₀, h₁, h₂]) (fun k => by fin_cases k; exacts [h₀', h₁', h₂']) hin.weight
    (hin.hp.trans (congrArg (mix w) (funext fun k => by fin_cases k <;> rfl))) (hin.hq.trans (congrArg (mix w) (funext fun k => by fin_cases k <;> rfl)))
    (fun i l hl => by
      have : (c.low.toList.drop L.k).getD i [] = c.low.getD (L.k + i) [] := by simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
      rw [this] at hl
      exact hc w hin _ l hl)
  intro N hN hNn
  exact key N hN (by rw [hlen]; omega)

end Packed

end Cores

end Malfatti
