import Modules.Cores.Walk
import Modules.Cores.GrowSound2
import Modules.Cores.Assemble

/-!
# One cell

`wins_sound`: if the discs at the three corners pass their checks and `wins` says `true`, the core loses for every shape in the cell: the discs are the means of the discs at the corners, with the growth of `grow`.
-/

namespace Malfatti

namespace Cores

namespace Check

variable {w : Fin 3 → ℝ}

/-! ### Triples of numbers -/

/-- The numbers of `x` are at most those of `y`. -/
def Three.Le (x y : Three) : Prop := x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c

lemma Three.real_le {x y : Three} (h : x.Le y) {u : ℝ} (hu : 0 < u) (i : Fin 3) : x.real u i ≤ y.real u i := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1 : (x.a : ℝ) ≤ y.a := by exact_mod_cast h1
  have h2 : (x.b : ℝ) ≤ y.b := by exact_mod_cast h2
  have h3 : (x.c : ℝ) ≤ y.c := by exact_mod_cast h3
  fin_cases i <;> simp only [Three.real] <;> simp <;> gcongr

lemma Three.real_nonneg (x : Three) {u : ℝ} (hu : 0 < u) (i : Fin 3) : 0 ≤ x.real u i := by
  fin_cases i <;> simp only [Three.real] <;> simp <;> positivity

lemma foldl_max_le (f : ℕ → Three) : ∀ (l : List ℕ) (e : Three), e.Le (l.foldl (fun e n => e.map₂ Nat.max (f n)) e) ∧ ∀ n ∈ l, (f n).Le (l.foldl (fun e n => e.map₂ Nat.max (f n)) e)
  | [], e => ⟨⟨le_rfl, le_rfl, le_rfl⟩, by simp⟩
  | n :: l, e => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := foldl_max_le f l (e.map₂ Nat.max (f n))
    rw [List.foldl_cons]
    refine ⟨⟨(Nat.le_max_left _ _).trans h1, (Nat.le_max_left _ _).trans h2, (Nat.le_max_left _ _).trans h3⟩, fun n' hn' => ?_⟩
    rcases List.mem_cons.1 hn' with rfl | hn'
    · exact ⟨(Nat.le_max_right _ _).trans h1, (Nat.le_max_right _ _).trans h2, (Nat.le_max_right _ _).trans h3⟩
    · exact h4 n' hn'

/-! ### The job -/

variable {K : Kind} {n m : ℕ} {L : Leaf} {F : List Tree}

lemma job_pairs {e : ℕ × ℕ} (he : e ∈ contacts L F) (h : 3 ≤ e.1) : (e.1 - 3, e.2) ∈ (job L F m).pairs :=
  List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, Nat.ble_eq_true_of_le h⟩, rfl⟩

lemma job_outer {e : ℕ × ℕ} (he : e ∈ contacts L F) (h : e.1 < 3) : (e.2, e.1) ∈ (job L F m).outer :=
  List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, Nat.ble_eq_true_of_le h⟩, rfl⟩

lemma job_touch {i node : ℕ} (hi : i < m) (h : (i, node) ∈ (job L F m).outer) : node ∈ (job L F m).touch.getD i [] := by
  have : (job L F m).touch.getD i [] = ((job L F m).outer.filter fun e => Nat.beq e.1 i).map (·.2) := by
    simp only [job]
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [this]
  exact List.mem_map.2 ⟨(i, node), List.mem_filter.2 ⟨h, Nat.beq_refl i⟩, rfl⟩

/-! ### Shapes -/

/-- All checks for the discs `d` at the shape `a`. -/
def ShapeP (K : Kind) (J : Job) (a : Param) (d : ℕ → IDisc) : Prop :=
  (∀ e ∈ J.pairs, ((d e.1).X - (d e.2).X) ^ 2 + ((d e.1).Y - (d e.2).Y) ^ 2 ≤ ((d e.1).R + (d e.2).R) ^ 2) ∧ ∀ e ∈ J.outer, Reach K a.P a.Q e.2 (d e.1).X (d e.1).Y (d e.1).R

lemma shapeOK_sound {J : Job} {a : Param} {d : Discs} (h : shapeOK K J a d = true) : ShapeP K J a (get d) := by
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun e he => overlap_sound (h.1 e he), fun e he => reach_sound (h.2 e he)⟩

/-! ### Discs in between -/

/-- The discs for the shape with weights `w`: means, with larger radii. -/
structure Between (w : Fin 3 → ℝ) (d₀ d₁ d₂ : ℕ → IDisc) (e : ℕ → Three) (x y r : ℕ → ℝ) : Prop where
  x : ∀ i, x i = mix w ![(d₀ i).X, (d₁ i).X, (d₂ i).X]
  y : ∀ i, y i = mix w ![(d₀ i).Y, (d₁ i).Y, (d₂ i).Y]
  r : ∀ i, r i = mix w ![(d₀ i).R, (d₁ i).R, (d₂ i).R] + bump w ((e i).real (2 ^ 20))

variable {d₀ d₁ d₂ : ℕ → IDisc} {e : ℕ → Three} {x y r : ℕ → ℝ} {a₀ a₁ a₂ : Param} {J : Job}

lemma Between.r_nonneg (h : Between w d₀ d₁ d₂ e x y r) (hw : IsWeight w) (i : ℕ) : 0 ≤ r i := by
  rw [h.r]
  refine add_nonneg (hw.le_mix fun k => ?_) (hw.bump_nonneg fun k => Three.real_nonneg _ (by positivity) k)
  fin_cases k
  exacts [(d₀ i).R_nonneg, (d₁ i).R_nonneg, (d₂ i).R_nonneg]

/-- Pairs of discs overlap in between. -/
lemma Between.overlap (h : Between w d₀ d₁ d₂ e x y r) (hw : IsWeight w) (h₀ : ShapeP K J a₀ d₀) (h₁ : ShapeP K J a₁ d₁) (h₂ : ShapeP K J a₂ d₂) {i j : ℕ} (hij : (i, j) ∈ J.pairs) :
    (x i - x j) ^ 2 + (y i - y j) ^ 2 ≤ (r i + r j) ^ 2 := by
  have hb : ∀ i, 0 ≤ bump w ((e i).real (2 ^ 20)) := fun i => hw.bump_nonneg fun k => Three.real_nonneg _ (by positivity) k
  have h3 := hw.overlap (x := ![(d₀ i).X - (d₀ j).X, (d₁ i).X - (d₁ j).X, (d₂ i).X - (d₂ j).X]) (y := ![(d₀ i).Y - (d₀ j).Y, (d₁ i).Y - (d₁ j).Y, (d₂ i).Y - (d₂ j).Y])
    (ρ := ![(d₀ i).R + (d₀ j).R, (d₁ i).R + (d₁ j).R, (d₂ i).R + (d₂ j).R])
    (fun k => by fin_cases k; exacts [add_nonneg (d₀ i).R_nonneg (d₀ j).R_nonneg, add_nonneg (d₁ i).R_nonneg (d₁ j).R_nonneg, add_nonneg (d₂ i).R_nonneg (d₂ j).R_nonneg])
    (fun k => by fin_cases k; exacts [h₀.1 (i, j) hij, h₁.1 (i, j) hij, h₂.1 (i, j) hij]) (add_nonneg (hb i) (hb j))
  rw [h.x, h.x, h.y, h.y, h.r, h.r]
  have e1 : mix w ![(d₀ i).X - (d₀ j).X, (d₁ i).X - (d₁ j).X, (d₂ i).X - (d₂ j).X] = mix w ![(d₀ i).X, (d₁ i).X, (d₂ i).X] - mix w ![(d₀ j).X, (d₁ j).X, (d₂ j).X] := by simp [mix]; ring
  have e2 : mix w ![(d₀ i).Y - (d₀ j).Y, (d₁ i).Y - (d₁ j).Y, (d₂ i).Y - (d₂ j).Y] = mix w ![(d₀ i).Y, (d₁ i).Y, (d₂ i).Y] - mix w ![(d₀ j).Y, (d₁ j).Y, (d₂ j).Y] := by simp [mix]; ring
  have e3 : mix w ![(d₀ i).R + (d₀ j).R, (d₁ i).R + (d₁ j).R, (d₂ i).R + (d₂ j).R] = mix w ![(d₀ i).R, (d₁ i).R, (d₂ i).R] + mix w ![(d₀ j).R, (d₁ j).R, (d₂ j).R] := by simp [mix]; ring
  rw [e1, e2, e3] at h3
  refine h3.trans (le_of_eq ?_); ring

/-- A disc reaches its outer nodes in between. -/
lemma Between.reach (h : Between w d₀ d₁ d₂ e x y r) (hw : IsWeight w) (h₀ : ShapeP K J a₀ d₀) (h₁ : ShapeP K J a₁ d₁) (h₂ : ShapeP K J a₂ d₂) {i node : ℕ} (hij : (i, node) ∈ J.outer)
    (hpq : K = .gap → mix w ![a₀.P, a₁.P, a₂.P] ≤ mix w ![a₀.Q, a₁.Q, a₂.Q] ^ 2) (he : (grow K a₀ a₁ a₂ node (d₀ i) (d₁ i) (d₂ i)).Le (e i)) :
    Reach K (mix w ![a₀.P, a₁.P, a₂.P]) (mix w ![a₀.Q, a₁.Q, a₂.Q]) node (x i) (y i) (r i) := by
  rw [h.x, h.y, h.r]
  exact grow_sound hw (h₀.2 (i, node) hij) (h₁.2 (i, node) hij) (h₂.2 (i, node) hij) hpq (hw.bump_le fun k => Three.real_le he (by positivity) k)
    (hw.bump_nonneg fun k => Three.real_nonneg _ (by positivity) k)

/-! ### Areas -/

/-- `v` is at most the number that is described by `q`. -/
def Square.Bounds (w : Fin 3 → ℝ) (v : ℝ) (q : Square) : Prop := v ≤ mix w (q.sq.real (2 ^ 40)) + bump w fun i => q.more.real (2 ^ 40) i - q.less.real (2 ^ 40) i

lemma sqDist_cast (a b : ℕ) : (sqDist a b : ℝ) = ((a : ℝ) - b) ^ 2 := dist_sq a b

lemma Between.square (h : Between w d₀ d₁ d₂ e x y r) (hw : IsWeight w) (i : ℕ) : (square (e i) (d₀ i).r (d₁ i).r (d₂ i).r).Bounds w (r i ^ 2) := by
  set r₀ := (d₀ i).r
  set r₁ := (d₁ i).r
  set r₂ := (d₂ i).r
  have hm := le_max3 r₀ r₁ r₂
  have he := le_max3 (e i).a (e i).b (e i).c
  set M := Nat.max r₀ (Nat.max r₁ r₂)
  have hE : (e i).max = Nat.max (e i).a (Nat.max (e i).b (e i).c) := rfl
  rw [← hE] at he
  set top := 2 * M + (e i).max / 3 + 1 with htop
  have ht : ((2 * M : ℕ) : ℝ) + ((e i).max : ℝ) / 3 ≤ top := by
    have h1 : (e i).max ≤ 3 * ((e i).max / 3 + 1) := (Nat.lt_mul_div_succ _ (by norm_num)).le
    have h2 : ((e i).max : ℝ) ≤ 3 * (((e i).max / 3 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [htop]; push_cast at h2 ⊢; linarith
  have hrk : ∀ d : IDisc, d.r ≤ M → 2 * d.R + ((e i).max / 2 ^ 20 : ℝ) / 3 ≤ (top : ℝ) / 2 ^ 20 := fun d hd => by
    have h1 : ((2 * d.r : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hd
    rw [le_div_iff₀ (by positivity)]
    push_cast at h1 ht ⊢; rw [r_cast] at h1; linarith
  have h1 := hw.mix_sq_le (r := ![(d₀ i).R, (d₁ i).R, (d₂ i).R]) (e := (e i).real (2 ^ 20)) (t := top / 2 ^ 20) (c := (e i).max / 2 ^ 20)
    (fun k => Three.real_nonneg _ (by positivity) k)
    (fun k => by
      have : (e i).Le ⟨(e i).max, (e i).max, (e i).max⟩ := he
      have := Three.real_le this (u := 2 ^ 20) (by positivity) k
      refine this.trans (le_of_eq ?_)
      fin_cases k <;> rfl)
    (fun k => by fin_cases k; exacts [hrk _ hm.1, hrk _ hm.2.1, hrk _ hm.2.2])
  rw [← h.r] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  · refine congrArg (mix w) (funext fun k => ?_)
    fin_cases k <;> simp [Check.square, Three.real, IDisc.R, r₀, r₁, r₂] <;> ring
  · refine congrArg (bump w) (funext fun k => ?_)
    fin_cases k <;> simp [Check.square, Three.real, IDisc.R, sqDist_cast, r₀, r₁, r₂, ← htop, M] <;> ring

lemma Square.Bounds.add {u v : ℝ} {p q : Square} (hp : p.Bounds w u) (hq : q.Bounds w v) : (p.add q).Bounds w (u + v) := by
  unfold Square.Bounds at *
  refine (add_le_add hp hq).trans (le_of_eq ?_)
  simp [Square.add, Three.map₂, Three.real, mix, bump]; ring

lemma squareSum_bounds {f : ℕ → Square} {v : ℕ → ℝ} (h : ∀ i, (f i).Bounds w (v i)) : ∀ k, (squareSum f k).Bounds w ((List.range k).map v).sum
  | 0 => by simp [squareSum, Square.Bounds, Three.real, mix, bump]
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append]
    simpa [squareSum] using (squareSum_bounds h k).add (h k)

/-! ### Discs in the faces -/

lemma foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl Nat.max a ∧ ∀ v ∈ l, v ≤ l.foldl Nat.max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons]
    refine ⟨(Nat.le_max_left _ _).trans (ih _).1, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (Nat.le_max_right _ _).trans (ih _).1
    · exact (ih _).2 v hv

lemma le_tau (m : ℕ) (inner leaves : List ℕ) {v : ℕ} (h : v ∈ leaves) : v ≤ tau m inner leaves := ((foldl_max leaves 0).2 v h).trans (Nat.le_max_left _ _)

lemma above_eq (τ : ℕ) (l : List ℕ) : above τ l = (l.map (· - τ)).sum := by
  have : ∀ a, l.foldl (fun s v => s + (v - τ)) a = a + (l.map (· - τ)).sum := by
    induction l with
    | nil => simp
    | cons b l ih => intro a; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  rw [above, this, zero_add]

/-- The sum over the discs in the faces: `f` = the numbers for the discs, for one corner or one pair of corners. -/
lemma best_eq (m : ℕ) (inner leaves : List ℕ) (f : ℕ → ℕ) :
    ((best m (inner.map f) (leaves.map f) : ℕ) : ℝ) = m * (tau m (inner.map f) (leaves.map f) : ℝ) + (inner.map fun i => ((f i - tau m (inner.map f) (leaves.map f) : ℕ) : ℝ)).sum := by
  simp only [best, above_eq, List.map_map]
  push_cast
  congr 1
  simp [Function.comp_def]

/-- A linear function of triples, summed over a list. -/
lemma sum_linear (l : List ℕ) (f : ℕ → Fin 3 → ℝ) (g : ℕ → Fin 3 → ℝ) :
    (l.map fun i => mix w (f i) + bump w (g i)).sum = mix w (fun k => (l.map fun i => f i k).sum) + bump w (fun k => (l.map fun i => g i k).sum) := by
  induction l with
  | nil => simp [mix, bump]
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; simp only [List.map_cons, List.sum_cons, mix, bump]; ring

lemma sum_le {l : List ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

lemma sum_div (l : List ℕ) (f : ℕ → ℝ) (u : ℝ) : (l.map f).sum / u = (l.map fun i => f i / u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, add_div, ih, List.map_cons, List.sum_cons]

/-- One comparison with greedy: `s`, `more - less` describe the sum of the areas. -/
lemma winsFor_sound (hw : IsWeight w) {c : Cell} {N : ℕ} {sq more less : Three} (h : winsFor c N sq more less = true) :
    ∃ l ∈ c.low.getD N [], mix w (sq.real (2 ^ 40)) + bump w (fun i => more.real (2 ^ 40) i - less.real (2 ^ 40) i) < mix w (l.real (2 ^ 40)) := by
  obtain ⟨l, hl, h⟩ := List.any_eq_true.1 h
  refine ⟨l, hl, ?_⟩
  simp only [covers, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have pos : ∀ {a b : ℕ}, Nat.blt 0 (a - b) = true → ((a - b : ℕ) : ℝ) = a - b ∧ (0 : ℝ) < a - b := fun {a b} h => by
    have h : 0 < a - b := Nat.le_of_ble_eq_true h
    have h' : b ≤ a := by omega
    refine ⟨Nat.cast_sub h', ?_⟩
    rw [← Nat.cast_sub h']; exact_mod_cast h
  obtain ⟨a0, b0⟩ := pos h0
  obtain ⟨a1, b1⟩ := pos h1
  obtain ⟨a2, b2⟩ := pos h2
  set s := l.map₂ Nat.sub sq with hs
  set e := more.map₂ Nat.sub less with he
  have sa : (s.a : ℝ) = l.a - sq.a := a0
  have sb : (s.b : ℝ) = l.b - sq.b := a1
  have sc : (s.c : ℝ) = l.c - sq.c := a2
  have key := hw.covers (s := s.real (2 ^ 40)) (e := e.real (2 ^ 40))
    (fun k => by
      fin_cases k
      · show (0 : ℝ) < s.a / 2 ^ 40; rw [sa]; exact div_pos b0 (by positivity)
      · show (0 : ℝ) < s.b / 2 ^ 40; rw [sb]; exact div_pos b1 (by positivity)
      · show (0 : ℝ) < s.c / 2 ^ 40; rw [sc]; exact div_pos b2 (by positivity))
    (by
      rcases h3 with ⟨⟨h3, h4⟩, h5⟩ | h3
      · left
        have h3 := cast_le h3
        have h4 := cast_le h4
        have h5 := cast_le h5
        push_cast at h3 h4 h5
        simp only [Three.real, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← add_div]
        exact ⟨by gcongr, by gcongr, by gcongr⟩
      · right
        have h3 : e.max < 3 * Nat.min s.a (Nat.min s.b s.c) := Nat.le_of_ble_eq_true h3
        have hm := min3_le s.a s.b s.c
        have hM := le_max3 e.a e.b e.c
        refine ⟨(e.max : ℝ) / 2 ^ 40, by positivity, fun k => ?_, fun k => ?_⟩
        · have : e.Le ⟨e.max, e.max, e.max⟩ := hM
          refine (Three.real_le this (by positivity) k).trans (le_of_eq ?_)
          fin_cases k <;> rfl
        · have f : ∀ t : ℕ, Nat.min s.a (Nat.min s.b s.c) ≤ t → (e.max : ℝ) / 2 ^ 40 < 3 * ((t : ℝ) / 2 ^ 40) := fun t ht => by
            have h4 : e.max < 3 * t := lt_of_lt_of_le h3 (Nat.mul_le_mul_left 3 ht)
            have h5 : (e.max : ℝ) < 3 * t := by exact_mod_cast h4
            rw [← mul_div_assoc]; gcongr
          fin_cases k
          exacts [f _ hm.1, f _ hm.2.1, f _ hm.2.2])
  have h4 : bump w (fun i => more.real (2 ^ 40) i - less.real (2 ^ 40) i) ≤ bump w (e.real (2 ^ 40)) := hw.bump_le fun k => by
    have f : ∀ a b : ℕ, (a : ℝ) / 2 ^ 40 - b / 2 ^ 40 ≤ ((a - b : ℕ) : ℝ) / 2 ^ 40 := fun a b => by
      rw [← sub_div]; have := le_sub_cast a b; gcongr
    fin_cases k
    exacts [f _ _, f _ _, f _ _]
  have h5 : mix w (s.real (2 ^ 40)) = mix w (l.real (2 ^ 40)) - mix w (sq.real (2 ^ 40)) := by
    simp only [Three.real, mix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sa, sb, sc]; ring
  linarith

/-! ### The cell -/

/-- How the coordinates of `Check` are embedded in the plane, for the shape `(p, q)` with outer nodes `v`. -/
structure View (K : Kind) (p q : ℝ) (v : Fin 3 → LVec) (emb : ℝ → ℝ → ℝ → Disc) : Prop where
  radius : ∀ x y r, (emb x y r).r = r
  overlap : ∀ x y r x' y' r', (x - x') ^ 2 + (y - y') ^ 2 ≤ (r + r') ^ 2 → Overlap (emb x y r) (emb x' y' r')
  reach : ∀ node (h : node < 3) x y r, Reach K p q node x y r → Reaches (v ⟨node, h⟩) (emb x y r)
  curv : ∀ i, 0 ≤ v i 2
  gap : K = .gap → p ≤ q ^ 2

/-- Greedy with `N` discs, described by `R`, has at least the value `x`. -/
def LowOf (R : List ℝ → Prop) (N : ℕ) (x : ℝ) : Prop := ∃ g : List ℝ, R g ∧ g.length = N ∧ x ≤ (g.map (· ^ 2)).sum

/-- The value of the discs in the faces, for all three corners or all three pairs of corners. -/
lemma best_three (hw : IsWeight w) (m' : ℕ) (inner leaves : List ℕ) (f : ℕ → Square) (v : ℕ → ℝ) (hv : ∀ i, (f i).Bounds w (v i)) :
    ∃ τ : ℝ, 0 ≤ τ ∧ (∀ i ∈ leaves, v i ≤ τ) ∧
      let sum := fun (g : Square → ℕ) => best m' ((inner.map f).map g) ((leaves.map f).map g)
      let A : Three := ⟨sum (·.sq.a), sum (·.sq.b), sum (·.sq.c)⟩
      let B : Three := ⟨sum (fun q => q.more.a - q.less.a), sum (fun q => q.more.b - q.less.b), sum (fun q => q.more.c - q.less.c)⟩
      m' * τ + (inner.map fun i => max 0 (v i - τ)).sum ≤ mix w (A.real (2 ^ 40)) + bump w (B.real (2 ^ 40)) := by
  -- the numbers for corner or pair `k`
  let s : Fin 3 → ℕ → ℕ := ![fun i => (f i).sq.a, fun i => (f i).sq.b, fun i => (f i).sq.c]
  let d : Fin 3 → ℕ → ℕ := ![fun i => (f i).more.a - (f i).less.a, fun i => (f i).more.b - (f i).less.b, fun i => (f i).more.c - (f i).less.c]
  let t : Fin 3 → ℕ := fun k => tau m' (inner.map (s k)) (leaves.map (s k))
  let u : Fin 3 → ℕ := fun k => tau m' (inner.map (d k)) (leaves.map (d k))
  have hb : ∀ i, v i ≤ mix w (fun k => (s k i : ℝ) / 2 ^ 40) + bump w fun k => (d k i : ℝ) / 2 ^ 40 := fun i => by
    refine (hv i).trans (add_le_add (le_of_eq ?_) (hw.bump_le fun k => ?_))
    · refine congrArg (mix w) (funext fun k => ?_); fin_cases k <;> rfl
    · have f : ∀ a b : ℕ, (a : ℝ) / 2 ^ 40 - b / 2 ^ 40 ≤ ((a - b : ℕ) : ℝ) / 2 ^ 40 := fun a b => by
        rw [← sub_div]; have := le_sub_cast a b; gcongr
      fin_cases k
      exacts [f _ _, f _ _, f _ _]
  refine ⟨mix w (fun k => (t k : ℝ) / 2 ^ 40) + bump w fun k => (u k : ℝ) / 2 ^ 40, add_nonneg (hw.le_mix fun k => by positivity) (hw.bump_nonneg fun k => by positivity), fun i hi => ?_, ?_⟩
  · refine (hb i).trans (add_le_add (hw.mix_le fun k => ?_) (hw.bump_le fun k => ?_))
    · have : (s k i : ℝ) ≤ t k := by exact_mod_cast le_tau _ _ _ (List.mem_map_of_mem hi)
      gcongr
    · have : (d k i : ℝ) ≤ u k := by exact_mod_cast le_tau _ _ _ (List.mem_map_of_mem hi)
      gcongr
  · have h1 : ∀ i ∈ inner, max 0 (v i - (mix w (fun k => (t k : ℝ) / 2 ^ 40) + bump w fun k => (u k : ℝ) / 2 ^ 40))
        ≤ mix w (fun k => ((s k i - t k : ℕ) : ℝ) / 2 ^ 40) + bump w (fun k => ((d k i - u k : ℕ) : ℝ) / 2 ^ 40) := fun i _ => by
      refine max_le (add_nonneg (hw.le_mix fun k => by positivity) (hw.bump_nonneg fun k => by positivity)) ?_
      have g : ∀ a b : ℕ, (a : ℝ) / 2 ^ 40 - b / 2 ^ 40 ≤ ((a - b : ℕ) : ℝ) / 2 ^ 40 := fun a b => by
        rw [← sub_div]; have := le_sub_cast a b; gcongr
      have g1 := hw.mix_le fun k => g (s k i) (t k)
      have g2 := hw.bump_le fun k => g (d k i) (u k)
      rw [mix_sub] at g1; rw [bump_sub] at g2
      linarith [hb i]
    refine (add_le_add le_rfl (sum_le h1)).trans (le_of_eq ?_)
    rw [sum_linear]
    have e1 : ∀ k, ((best m' ((inner.map f).map (![(·.sq.a), (·.sq.b), (·.sq.c)] k)) ((leaves.map f).map (![(·.sq.a), (·.sq.b), (·.sq.c)] k)) : ℕ) : ℝ) / 2 ^ 40
        = m' * ((t k : ℝ) / 2 ^ 40) + (inner.map fun i => ((s k i - t k : ℕ) : ℝ) / 2 ^ 40).sum := fun k => by
      have h := best_eq m' inner leaves (s k)
      have h2 : ((inner.map f).map (![(·.sq.a), (·.sq.b), (·.sq.c)] k)) = inner.map (s k) ∧ ((leaves.map f).map (![(·.sq.a), (·.sq.b), (·.sq.c)] k)) = leaves.map (s k) := by
        constructor <;> rw [List.map_map] <;> fin_cases k <;> rfl
      rw [h2.1, h2.2, h, add_div, sum_div, mul_div_assoc]
    have e2 : ∀ k, ((best m' ((inner.map f).map (![fun q => q.more.a - q.less.a, fun q => q.more.b - q.less.b, fun q => q.more.c - q.less.c] k))
        ((leaves.map f).map (![fun q => q.more.a - q.less.a, fun q => q.more.b - q.less.b, fun q => q.more.c - q.less.c] k)) : ℕ) : ℝ) / 2 ^ 40
        = m' * ((u k : ℝ) / 2 ^ 40) + (inner.map fun i => ((d k i - u k : ℕ) : ℝ) / 2 ^ 40).sum := fun k => by
      have h := best_eq m' inner leaves (d k)
      have h2 : ((inner.map f).map (![fun q => q.more.a - q.less.a, fun q => q.more.b - q.less.b, fun q => q.more.c - q.less.c] k)) = inner.map (d k)
          ∧ ((leaves.map f).map (![fun q => q.more.a - q.less.a, fun q => q.more.b - q.less.b, fun q => q.more.c - q.less.c] k)) = leaves.map (d k) := by
        constructor <;> rw [List.map_map] <;> fin_cases k <;> rfl
      rw [h2.1, h2.2, h, add_div, sum_div, mul_div_assoc]
    have a0 := e1 0
    have a1 := e1 1
    have a2 := e1 2
    have b0 := e2 0
    have b1 := e2 1
    have b2 := e2 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a0 a1 a2 b0 b1 b2
    simp only [mix, bump, Three.real, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a0, a1, a2, b0, b1, b2]
    ring

/-- **One cell.** -/
theorem wins_sound {p q : ℝ} {v : Fin 3 → LVec} {emb : ℝ → ℝ → ℝ → Disc} {R : List ℝ → Prop} (hF : Fits n L F m) (hV : View K p q v emb) {c : Cell} {d₀ d₁ d₂ : Discs}
    (h : wins K n (job L F m) c d₀ d₁ d₂ = true) (h₀ : ShapeP K (job L F m) c.a₀ (get d₀)) (h₁ : ShapeP K (job L F m) c.a₁ (get d₁)) (h₂ : ShapeP K (job L F m) c.a₂ (get d₂))
    (hc : CellFine p q (LowOf R) c c.a₀ c.a₁ c.a₂) (hw : ∃ w, In p q c.a₀ c.a₁ c.a₂ w) : ∀ N, L.k ≤ N → N ≤ n → LosesIn v R L N := by
  obtain ⟨w, hin⟩ := hw
  have hw := hin.weight
  obtain ⟨_, _, _, hlow⟩ := hc
  have hlow := hlow w hin
  set J := job L F m with hJ
  set e : ℕ → Three := growth K J c.a₀ c.a₁ c.a₂ d₀ d₁ d₂ with he
  let x : ℕ → ℝ := fun i => mix w ![(get d₀ i).X, (get d₁ i).X, (get d₂ i).X]
  let y : ℕ → ℝ := fun i => mix w ![(get d₀ i).Y, (get d₁ i).Y, (get d₂ i).Y]
  let r : ℕ → ℝ := fun i => mix w ![(get d₀ i).R, (get d₁ i).R, (get d₂ i).R] + bump w ((e i).real (2 ^ 20))
  have hB : Between w (get d₀) (get d₁) (get d₂) e x y r := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hr := hB.r_nonneg hw
  set E : ℕ → Disc := fun i => emb (x i) (y i) (r i) with hE
  have hEr : ∀ i, (E i).r = r i := fun i => hV.radius _ _ _
  have hcon : ∀ e ∈ contacts L F, Hit v E e.1 (E e.2) := fun a ha => by
    by_cases h3 : a.1 < 3
    · simp only [Hit, h3, dite_eq_left]
      refine hV.reach _ h3 _ _ _ ?_
      have ho : (a.2, a.1) ∈ J.outer := job_outer ha h3
      have h4 := hB.reach hw h₀ h₁ h₂ ho (fun hK => by rw [← hin.hp, ← hin.hq]; exact hV.gap hK)
        ((foldl_max_le (fun node => grow K c.a₀ c.a₁ c.a₂ node (get d₀ a.2) (get d₁ a.2) (get d₂ a.2)) _ _).2 _ (job_touch (hF.lt a ha) ho))
      rw [← hin.hp, ← hin.hq] at h4
      exact h4
    · simp only [Hit, h3, dite_eq_right, not_false_eq_true]
      exact hV.overlap _ _ _ _ _ _ (hB.overlap hw h₀ h₁ h₂ (job_pairs ha (by omega)))
  have hsq : ∀ i, (squareOf K J c.a₀ c.a₁ c.a₂ d₀ d₁ d₂ i).Bounds w (r i ^ 2) := hB.square hw
  -- what `wins` says
  unfold wins at h
  rw [Bool.cond_eq_ite] at h
  split at h
  swap
  · exact absurd h (by simp)
  rw [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h5, h6⟩ := h
  have hsum := squareSum_bounds hsq J.k
  have hk : J.k = L.k := rfl
  intro N hN hNn
  by_cases hNk : N = L.k
  · obtain ⟨l, hl, h7⟩ := winsFor_sound hw h5
    obtain ⟨g, hg, hgN, h8⟩ := hlow _ l hl
    refine losesIn_of_contacts (τ := 0) hF hV.curv (fun i => (hEr i).symm ▸ hr i) hcon hN hNn le_rfl (fun h => absurd hNk h) hg (hgN.trans hNk.symm) ?_
    rw [ite_eq_left hNk]
    simp only [hEr]
    rw [hk] at hsum
    have := lt_of_le_of_lt hsum h7
    linarith
  · have h6 := h6.resolve_left fun h => hNk (by have := Nat.le_of_ble_eq_true h; omega)
    obtain ⟨m', rfl⟩ : ∃ m', N = L.k + (m' + 1) := ⟨N - L.k - 1, by omega⟩
    have h7 := List.all_eq_true.1 h6 m' (List.mem_range.2 (by omega))
    obtain ⟨l, hl, h7⟩ := winsFor_sound hw h7
    obtain ⟨g, hg, hgN, h8⟩ := hlow _ l hl
    obtain ⟨τ, h9, h10, h11⟩ := best_three hw (m' + 1) J.inner J.leaves _ _ hsq
    refine losesIn_of_contacts (τ := τ) hF hV.curv (fun i => (hEr i).symm ▸ hr i) hcon hN hNn h9 (fun _ i hi => by rw [hEr]; exact h10 i hi) hg hgN ?_
    rw [ite_eq_right hNk]
    simp only [hEr]
    have e1 : L.k + (m' + 1) - L.k = m' + 1 := by omega
    rw [e1]
    rw [hk] at hsum h7
    refine lt_of_le_of_lt (add_le_add hsum h11) (lt_of_le_of_lt (le_of_eq ?_) (lt_of_lt_of_le h7 h8))
    simp only [mix, bump, Three.real, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring

end Check

end Cores

end Malfatti
