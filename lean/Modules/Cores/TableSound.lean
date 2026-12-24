import Modules.Cores.Bounds
import Modules.Cores.WinSound

/-!
# The table of bounds for greedy

`Model K p q R ρ t`: the radii `ρ` of the gasket discs of a region with shape `(p, q)`. `build_sound`: the table that `build` makes from any plan is right. `tables_sound`: every shape is in one of the tables.
-/

namespace Malfatti

namespace Cores

namespace Check

/-- The label belongs to a disc of the region. -/
def Good : Kind → Label → Prop
  | .triangle, .incircle => True
  | .triangle, .chain i _ => i < 3
  | .triangle, .gap i _ _ p => i < 3 ∧ ∀ x ∈ p, x < 3
  | .corner, .chain i _ => i = 0
  | .corner, .gap i _ _ p => i = 0 ∧ ∀ x ∈ p, x < 3
  | .gap, .gap i b j p => i = 0 ∧ b = false ∧ j = 0 ∧ ∀ x ∈ p, x < 3
  | _, _ => False

/-- The tangent of half the angle `i`. -/
noncomputable def half (p q : ℝ) : ℕ → ℝ
  | 0 => (1 - p * q) / (p + q)
  | 1 => p
  | _ => q

/-- The curvatures of the gasket discs. -/
noncomputable def curvR (K : Kind) (p q : ℝ) (t : ℕ → ℝ) : Label → ℝ
  | .incircle => 1
  | .chain i j => match K with
    | .triangle => 1 / t i ^ (2 * j + 2)
    | _ => 1 / t i ^ (2 * j)
  | .gap i _ j s => match K with
    | .triangle => walkR 0 ((1 / t i) ^ (2 * j)) ((1 / t i) ^ (2 * j + 2)) ((1 / t i) ^ (2 * j + 1)) s
    | .corner => match j with
      | 0 => walkR 0 (p ^ 2) 1 p s
      | j + 1 => walkR 0 ((1 / t i) ^ (2 * j)) ((1 / t i) ^ (2 * j + 2)) ((1 / t i) ^ (2 * j + 1)) s
    | .gap => walkR p 1 ((q ^ 2 - p) / (1 + p)) q s

/-- The shapes of the regions. -/
def Shape : Kind → ℝ → ℝ → Prop
  | .triangle, p, q => 0 < p ∧ p ≤ q ∧ q ^ 2 + 2 * p * q ≤ 1
  | .corner, p, q => 0 < p ∧ p < 1 ∧ p = q
  | .gap, p, q => GapShape p q

/-- The radii `ρ` of the gasket discs in a region of shape `(p, q)`. -/
structure Model (K : Kind) (p q : ℝ) (R : List ℝ → Prop) (ρ : Label → ℝ) (t : ℕ → ℝ) : Prop where
  shape : Shape K p q
  list : ∀ l : List Label, l.Nodup → (∀ a ∈ l, Good K a) → R (l.map ρ)
  pos : ∀ a, Good K a → 0 < ρ a
  curv : ∀ a, Good K a → 1 / ρ a = curvR K p q t a
  t_pos : K ≠ .gap → ∀ i < 3, 0 < t i
  triangle : K = .triangle → ∀ i < 3, 1 - t i ^ 2 = 2 * t i * half p q i
  corner : K = .corner → t 0 = p

variable {K : Kind} {p q : ℝ} {R : List ℝ → Prop} {ρ : Label → ℝ} {t : ℕ → ℝ} {a₀ a₁ a₂ : Param} {w : Fin 3 → ℝ}

lemma In.p_ub (h : In p q a₀ a₁ a₂ w) : Ub w p ⟨0x4000 * a₀.p, 0x4000 * a₁.p, 0x4000 * a₂.p⟩ := by
  unfold Ub; rw [h.hp]; refine le_of_eq (congrArg (mix w) (funext fun k => ?_))
  fin_cases k <;> simp [Three.real, Param.P] <;> ring

lemma In.q_ub (h : In p q a₀ a₁ a₂ w) : Ub w q ⟨0x4000 * a₀.q, 0x4000 * a₁.q, 0x4000 * a₂.q⟩ := by
  unfold Ub; rw [h.hq]; refine le_of_eq (congrArg (mix w) (funext fun k => ?_))
  fin_cases k <;> simp [Three.real, Param.Q] <;> ring

lemma In.hp' (h : In p q a₀ a₁ a₂ w) : p = mix w fun k => (pick a₀ a₁ a₂ k).P := by rw [h.hp]; exact congrArg (mix w) (funext fun k => (pick_P _ _ _ k).symm)
lemma In.hq' (h : In p q a₀ a₁ a₂ w) : q = mix w fun k => (pick a₀ a₁ a₂ k).Q := by rw [h.hq]; exact congrArg (mix w) (funext fun k => (pick_Q _ _ _ k).symm)

/-! ### The numbers that the curvatures are made of -/

lemma tans_sound (h : In p q a₀ a₁ a₂ w) (hs : Shape .triangle p q) {i : ℕ} (hi : i < 3) {v : Three} (hv : tans a₀ a₁ a₂ i = some v) : Ub w (half p q i) v := by
  obtain ⟨hp, hpq, _⟩ := hs
  match i, hi with
  | 0, _ =>
    simp only [tans, Bool.cond_eq_ite] at hv
    split at hv
    swap
    · exact absurd hv (by simp)
    rename_i hc
    rw [Bool.and_eq_true] at hc
    obtain rfl := Option.some.inj hv
    set V := thirdOf a₀ a₁ a₂
    have h1 := pairs3_all hc.2 fun k l => by simp only [Nat.mul_comm, Nat.add_comm]
    set a := pick a₀ a₁ a₂ with ha
    have h2 := h.weight.polar_le (c := 2) (fun k l => ((a k).P + (a k).Q) * V.real (2 ^ 30) l + ((a l).P + (a l).Q) * V.real (2 ^ 30) k + ((a k).P * (a l).Q + (a l).P * (a k).Q)) fun k l => by
      have h3 := cast_le (h1 k l)
      simp only [← get_real]
      push_cast at h3
      simp only [p_cast, q_cast] at h3
      have : ((a k).P + (a k).Q) * (V.get l / 2 ^ 30) + ((a l).P + (a l).Q) * (V.get k / 2 ^ 30) + ((a k).P * (a l).Q + (a l).P * (a k).Q)
          = (((a k).P * 2 ^ 16 + (a k).Q * 2 ^ 16) * V.get l + ((a l).P * 2 ^ 16 + (a l).Q * 2 ^ 16) * V.get k
            + 16384 * ((a k).P * 2 ^ 16 * ((a l).Q * 2 ^ 16) + (a l).P * 2 ^ 16 * ((a k).Q * 2 ^ 16))) / 2 ^ 46 := by ring
      rw [this, le_div_iff₀ (by positivity)]
      linarith
    have h3 : (mix w fun k => mix w fun l => ((a k).P + (a k).Q) * V.real (2 ^ 30) l + ((a l).P + (a l).Q) * V.real (2 ^ 30) k + ((a k).P * (a l).Q + (a l).P * (a k).Q))
        = 2 * ((p + q) * mix w (V.real (2 ^ 30)) + p * q) := by
      rw [h.hp', h.hq']; unfold mix; ring
    rw [h3] at h2
    show (1 - p * q) / (p + q) ≤ _
    rw [div_le_iff₀ (by linarith)]
    linarith
  | 1, _ => obtain rfl := Option.some.inj hv; exact h.p_ub
  | 2, _ => obtain rfl := Option.some.inj hv; exact h.q_ub

lemma atoms_triangle (hM : Model .triangle p q R ρ t) (h : In p q a₀ a₁ a₂ w) {i : ℕ} (hi : i < 3) {s : Three} (hs : atoms .triangle a₀ a₁ a₂ i = some s) : Ub w (1 / t i) s := by
  simp only [atoms] at hs
  split at hs
  · rename_i v hv
    simp only [Bool.cond_eq_ite] at hs
    split at hs
    · rename_i hc
      obtain rfl := Option.some.inj hs
      exact inv_ub h.weight (hM.t_pos (by simp) i hi) (hM.triangle rfl i hi) (tans_sound h hM.shape hi hv) hc
    · exact absurd hs (by simp)
  · exact absurd hs (by simp)

lemma atoms_corner (hM : Model .corner p q R ρ t) (h : In p q a₀ a₁ a₂ w) {i : ℕ} {s : Three} (hs : atoms .corner a₀ a₁ a₂ i = some s) : Ub w (1 / t 0) s := by
  have hp : 0 < p := hM.shape.1
  simp only [atoms, Bool.cond_eq_ite] at hs
  split at hs
  swap
  · exact absurd hs (by simp)
  rename_i hc
  rw [Bool.and_eq_true] at hc
  obtain rfl := Option.some.inj hs
  set S : Three := ⟨0x400000000000 / a₀.p + 1, 0x400000000000 / a₁.p + 1, 0x400000000000 / a₂.p + 1⟩
  have h1 := pairs3_all hc.2 fun k l => by simp only [Nat.add_comm]
  set a := pick a₀ a₁ a₂ with ha
  have h2 := h.weight.polar_le (c := 2) (fun k l => S.real (2 ^ 30) k * (a l).P + S.real (2 ^ 30) l * (a k).P) fun k l => by
    have h3 := cast_le (h1 k l)
    simp only [← get_real]
    push_cast at h3
    simp only [p_cast] at h3
    have : (S.get k : ℝ) / 2 ^ 30 * (a l).P + S.get l / 2 ^ 30 * (a k).P = (S.get k * ((a l).P * 2 ^ 16) + S.get l * ((a k).P * 2 ^ 16)) / 2 ^ 46 := by ring
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  rw [polar_two w (S.real (2 ^ 30)) fun k => (a k).P, ← h.hp'] at h2
  rw [hM.corner rfl]
  show 1 / p ≤ _
  rw [div_le_iff₀ hp]
  linarith

lemma atoms_gap (hs : Shape .gap p q) (h : In p q a₀ a₁ a₂ w) {i : ℕ} {s : Three} (hs' : atoms .gap a₀ a₁ a₂ i = some s) : Ub w ((q ^ 2 - p) / (1 + p)) s := by
  have hp : 0 ≤ p := hs.1
  simp only [atoms, Bool.cond_eq_ite] at hs'
  split at hs'
  swap
  · exact absurd hs' (by simp)
  rename_i hc
  obtain rfl := Option.some.inj hs'
  set S : Three := ⟨((a₀.q * a₀.q - 0x10000 * a₀.p) * 0x4000) / (0x10000 + a₀.p) + 1, ((a₁.q * a₁.q - 0x10000 * a₁.p) * 0x4000) / (0x10000 + a₁.p) + 1,
    ((a₂.q * a₂.q - 0x10000 * a₂.p) * 0x4000) / (0x10000 + a₂.p) + 1⟩
  have h1 := pairs3_all hc fun k l => by simp only [Nat.mul_comm, Nat.add_comm]
  set a := pick a₀ a₁ a₂ with ha
  have h2 := h.weight.polar_le (c := 0) (fun k l => (1 + (a k).P) * (1 + S.real (2 ^ 30) l) + (1 + (a l).P) * (1 + S.real (2 ^ 30) k) - 2 * ((a k).Q * (a l).Q + 1)) fun k l => by
    have h3 := cast_le (h1 k l)
    simp only [← get_real]
    push_cast at h3
    simp only [p_cast, q_cast] at h3
    have : (1 + (a k).P) * (1 + (S.get l : ℝ) / 2 ^ 30) + (1 + (a l).P) * (1 + (S.get k : ℝ) / 2 ^ 30) - 2 * ((a k).Q * (a l).Q + 1)
        = ((65536 + (a k).P * 2 ^ 16) * (1073741824 + S.get l) + (65536 + (a l).P * 2 ^ 16) * (1073741824 + S.get k) - 32768 * ((a k).Q * 2 ^ 16 * ((a l).Q * 2 ^ 16) + 4294967296)) / 2 ^ 46 := by ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  have h3 : (mix w fun k => mix w fun l => (1 + (a k).P) * (1 + S.real (2 ^ 30) l) + (1 + (a l).P) * (1 + S.real (2 ^ 30) k) - 2 * ((a k).Q * (a l).Q + 1))
      = 2 * ((1 + p) * (1 + mix w (S.real (2 ^ 30))) - (q ^ 2 + 1)) := by
    have hw2 : w 2 = 1 - w 0 - w 1 := by linarith [h.weight.sum]
    rw [h.hp', h.hq']; simp only [mix, hw2]; ring
  rw [h3] at h2
  show (q ^ 2 - p) / (1 + p) ≤ _
  rw [div_le_iff₀ (by linarith)]
  linarith

/-! ### Curvatures and radii -/

lemma all_lt {s : List ℕ} (h : (s.all fun x => Nat.blt x 3) = true) : ∀ x ∈ s, x < 3 := fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 h x hx)

lemma curvature_sound (hM : Model K p q R ρ t) (h : In p q a₀ a₁ a₂ w) {l : Label} {c : Three} (hc : curvature K a₀ a₁ a₂ (atoms K a₀ a₁ a₂) l = some c) :
    Good K l ∧ Ub w (1 / ρ l) c := by
  suffices h' : Good K l ∧ Ub w (curvR K p q t l) c from ⟨h'.1, by rw [hM.curv l h'.1]; exact h'.2⟩
  have hw := h.weight
  match l with
  | .incircle =>
    match K, hM with
    | .triangle, _ => obtain rfl := Option.some.inj hc; exact ⟨trivial, .one hw⟩
    | .corner, _ => simp [curvature] at hc
    | .gap, _ => simp [curvature] at hc
  | .chain i j =>
    match K, i, j, hM with
    | .corner, 0, 0, _ => obtain rfl := Option.some.inj hc; exact ⟨rfl, by simpa [curvR] using Ub.one hw⟩
    | .corner, 0, j + 1, _ => simp [curvature] at hc
    | .corner, i + 1, j, _ => simp [curvature] at hc
    | .triangle, i, j, _ => simp [curvature] at hc
    | .gap, i, j, _ => simp [curvature] at hc
  | .gap i b j s =>
    simp only [curvature, Bool.cond_eq_ite] at hc
    split at hc
    swap
    · exact absurd hc (by simp)
    rename_i hs
    have hs := all_lt hs
    match K, hM with
    | .triangle, hM =>
      simp only at hc
      split at hc
      swap
      · exact absurd hc (by simp)
      rename_i hi
      have hi : i < 3 := Nat.le_of_ble_eq_true hi
      obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.1 hc
      have h2 := atoms_triangle hM h hi h1
      have h3 : 0 ≤ 1 / t i := by have := hM.t_pos (by simp) i hi; positivity
      exact ⟨⟨hi, hs⟩, Ub.walk s .zero (h2.pow hw h3 _) (h2.pow hw h3 _) (h2.pow hw h3 _)⟩
    | .corner, hM =>
      match i, j, hc with
      | 0, 0, hc =>
        obtain rfl := Option.some.inj hc
        exact ⟨⟨rfl, hs⟩, Ub.walk s .zero (h.p_ub.pow hw hM.shape.1.le 2) (.one hw) h.p_ub⟩
      | 0, j + 1, hc =>
        obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.1 hc
        have h2 := atoms_corner hM h h1
        have h3 : 0 ≤ 1 / t 0 := by have := hM.t_pos (by simp) 0 (by norm_num); positivity
        exact ⟨⟨rfl, hs⟩, Ub.walk s .zero (h2.pow hw h3 _) (h2.pow hw h3 _) (h2.pow hw h3 _)⟩
      | i + 1, j, hc => simp at hc
    | .gap, hM =>
      match i, b, j, hc with
      | 0, false, 0, hc =>
        obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.1 hc
        exact ⟨⟨rfl, rfl, rfl, hs⟩, Ub.walk s h.p_ub (.one hw) (atoms_gap hM.shape h h1) h.q_ub⟩
      | i + 1, _, _, hc => simp at hc
      | 0, true, _, hc => simp at hc
      | 0, false, j + 1, hc => simp at hc

lemma chain_sq {r t : ℝ} {m : ℕ} (h : 1 / r = 1 / t ^ (2 * m + 2)) : r ^ 2 = t ^ (4 * m + 4) := by
  have : r = t ^ (2 * m + 2) := by simpa using congrArg (fun x : ℝ => x⁻¹) h
  rw [this, ← pow_mul]; congr 1; ring

lemma square_sound (hM : Model K p q R ρ t) (h : In p q a₀ a₁ a₂ w) {l : Label} {y : ℕ} {c : IThree} (hc : square? K a₀ a₁ a₂ (atoms K a₀ a₁ a₂) l y = some c) :
    Good K l ∧ mix w (c.real (2 ^ 40)) ≤ ρ l ^ 2 := by
  have hw := h.weight
  have other : ∀ {c}, (curvature K a₀ a₁ a₂ (atoms K a₀ a₁ a₂) l).map (fun c => (⟨tangent y c.a, tangent y c.b, tangent y c.c⟩ : IThree)) = some c → Good K l ∧ mix w (c.real (2 ^ 40)) ≤ ρ l ^ 2 := fun {c} hc => by
    obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨h2, h3⟩ := curvature_sound hM h h1
    exact ⟨h2, tangent_bound hw (hM.pos l h2) h3 y⟩
  unfold square? at hc
  dsimp only at hc
  split at hc
  · -- the chain in a triangle
    rename_i i j
    simp only [Bool.cond_eq_ite] at hc
    split at hc
    swap
    · exact absurd hc (by simp)
    rename_i hi
    rw [Bool.and_eq_true] at hi
    obtain ⟨hi, hy⟩ := hi
    have hi : i < 3 := Nat.le_of_ble_eq_true hi
    have hy : y ≤ 0x40000000 := Nat.le_of_ble_eq_true hy
    obtain ⟨v, h1, rfl⟩ := Option.map_eq_some_iff.1 hc
    have hv := tans_sound h hM.shape hi h1
    have ht := hM.t_pos (by simp) i hi
    have hg : Good .triangle (.chain i j) := hi
    refine ⟨hg, ?_⟩
    rw [chain_sq (hM.curv _ hg)]
    refine pow_bound hw ht.le (4 * j + 2) _ (l := ⟨tanTangent y _ v.a, tanTangent y _ v.b, tanTangent y _ v.c⟩) ?_
    set α := Nat.sqrt (0x1000000000000000 - y * y)
    have hα : (α / 2 ^ 30 : ℝ) ^ 2 + (y / 2 ^ 30) ^ 2 ≤ 1 := by
      have h2 : α * α ≤ 0x1000000000000000 - y * y := Nat.sqrt_le _
      have h3 : y * y ≤ 0x40000000 * 0x40000000 := Nat.mul_le_mul hy hy
      have h4 : α * α + y * y ≤ 0x1000000000000000 := by omega
      have h5 : (α : ℝ) * α + y * y ≤ 0x1000000000000000 := by exact_mod_cast h4
      rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      nlinarith
    have hh : 0 ≤ half p q i := by
      have hp := hM.shape.1
      have hpq := hM.shape.2.1
      have h2 := hM.shape.2.2
      match i, hi with
      | 0, _ => exact div_nonneg (by nlinarith) (by linarith)
      | 1, _ => exact hp.le
      | 2, _ => exact hp.le.trans hpq
    refine le_trans ?_ (tan_ge_tangent ht hh (hM.triangle rfl i hi) hα)
    have hβ : (0 : ℝ) ≤ 1 - y / 2 ^ 30 := by
      rw [sub_nonneg, div_le_one (by positivity)]
      have : (y : ℝ) ≤ 0x40000000 := by exact_mod_cast hy
      linarith
    have h2 : mix w (IThree.real ⟨tanTangent y α v.a, tanTangent y α v.b, tanTangent y α v.c⟩ (2 ^ 30)) ≤ mix w fun k => (α / 2 ^ 30 : ℝ) - (1 - y / 2 ^ 30) * v.real (2 ^ 30) k := hw.mix_le fun k => by
      fin_cases k
      exacts [tanTangent_le hy α v.a, tanTangent_le hy α v.b, tanTangent_le hy α v.c]
    refine h2.trans ?_
    rw [mix_sub, mix_smul, hw.mix_const]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hv hβ) _
  · -- the chain in a corner
    rename_i j
    obtain rfl := Option.some.inj hc
    have hg : Good .corner (.chain 0 (j + 1)) := rfl
    refine ⟨hg, ?_⟩
    rw [chain_sq (hM.curv _ hg), hM.corner rfl]
    refine pow_bound hw hM.shape.1.le (4 * j + 2) y (l := ⟨((0x4000 * a₀.p : ℕ) : ℤ), ((0x4000 * a₁.p : ℕ) : ℤ), ((0x4000 * a₂.p : ℕ) : ℤ)⟩) (le_of_eq ?_)
    rw [h.hp]
    refine congrArg (mix w) (funext fun k => ?_)
    fin_cases k <;> simp [IThree.real, Param.P] <;> ring
  · exact other hc

/-! ### Lists of discs -/

lemma sums_sound (hM : Model K p q R ρ t) (h : In p q a₀ a₁ a₂ w) : ∀ (l : List (Label × ℕ)) (s x : IThree) (N : ℕ), (sums K a₀ a₁ a₂ (atoms K a₀ a₁ a₂) s l)[N]? = some x →
    N ≤ l.length ∧ (∀ a ∈ (l.take N).map (·.1), Good K a) ∧ mix w (x.real (2 ^ 40)) ≤ mix w (s.real (2 ^ 40)) + (((l.take N).map (·.1)).map fun a => ρ a ^ 2).sum
  | [], s, x, N, hx => by
    match N, hx with
    | 0, hx => obtain rfl := Option.some.inj hx; simp
    | N + 1, hx => simp [sums] at hx
  | (a, y) :: l, s, x, N, hx => by
    match N, hx with
    | 0, hx =>
      have : x = s := by
        unfold sums at hx
        split at hx <;> simpa using hx.symm
      subst this; simp
    | N + 1, hx =>
      unfold sums at hx
      split at hx
      · simp at hx
      · rename_i c hc
        obtain ⟨h1, h2, h3⟩ := sums_sound hM h l _ x N (by simpa using hx)
        obtain ⟨h4, h5⟩ := square_sound hM h hc
        refine ⟨by simpa using h1, fun b hb => ?_, h3.trans ?_⟩
        · rw [List.take_succ_cons, List.map_cons, List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact h4
          · exact h2 b hb
        · rw [List.take_succ_cons, List.map_cons, List.map_cons, List.sum_cons]
          have h6 : mix w (IThree.real ⟨s.a + c.a, s.b + c.b, s.c + c.c⟩ (2 ^ 40)) = mix w (s.real (2 ^ 40)) + mix w (c.real (2 ^ 40)) := by
            simp [IThree.real, mix]; ring
          rw [h6]; linarith

lemma lows_sound (hM : Model K p q R ρ t) (h : In p q a₀ a₁ a₂ w) (n : ℕ) (ls : List (List (Label × ℕ))) (N : ℕ) :
    ∀ l ∈ (lows K n a₀ a₁ a₂ ls).getD N [], LowOf R N (mix w (l.real (2 ^ 40))) := by
  intro x hx
  unfold lows at hx
  dsimp only at hx
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at hx
  by_cases hN : N < n + 1
  swap
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hN)] at hx; simp at hx
  rw [List.getElem?_range hN] at hx
  simp only [Option.map_some, Option.getD_some, List.mem_filterMap, List.mem_map] at hx
  obtain ⟨s, ⟨l, _, rfl⟩, hx⟩ := hx
  simp only [Bool.cond_eq_ite, decide_eq_true_eq] at hx
  split at hx
  · exact absurd hx (by simp)
  · rename_i y hy
    split at hy
    swap
    · simp at hy
    rename_i hnd
    rw [List.getElem?_toArray] at hy
    obtain ⟨h1, h2, h3⟩ := sums_sound hM h l _ y N hy
    split at hx
    swap
    · exact absurd hx (by simp)
    rename_i h0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨⟨ha, hb⟩, hc⟩ := h0
    obtain rfl := Option.some.inj hx
    refine ⟨((l.take N).map (·.1)).map ρ, hM.list _ ?_ h2, by simp [h1], ?_⟩
    · rw [List.map_take]; exact hnd.sublist (List.take_sublist _ _)
    · have e : Three.real (2 ^ 40) ⟨y.a.toNat, y.b.toNat, y.c.toNat⟩ = y.real (2 ^ 40) := by
        have f : ∀ z : ℤ, 0 ≤ z → ((z.toNat : ℕ) : ℝ) = z := fun z hz => by exact_mod_cast Int.toNat_of_nonneg hz
        simp only [Three.real, IThree.real, f _ ha, f _ hb, f _ hc]
      rw [e, List.map_map]
      refine h3.trans (le_of_eq ?_)
      have : mix w (IThree.real ⟨0, 0, 0⟩ (2 ^ 40)) = 0 := by simp [IThree.real, mix]
      rw [this, zero_add]; rfl

/-! ### Cells without shapes -/

lemma exists_weight (hw : IsWeight w) {x : Fin 3 → ℝ} (h : 0 < mix w x) : ∃ k, 0 < w k ∧ x k ≠ 0 := by
  by_contra hc
  push Not at hc
  have : ∀ k, w k * x k = 0 := fun k => by
    rcases (hw.nonneg k).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [hc k h, mul_zero]
  have h0 : mix w x = 0 := by unfold mix; rw [this 0, this 1, this 2]; ring
  linarith

lemma empty_sound (hs : Shape K p q) (h : empty K a₀ a₁ a₂ = true) : ∀ w, ¬ In p q a₀ a₁ a₂ w := by
  intro w hin
  have hw := hin.weight
  set a := pick a₀ a₁ a₂ with ha
  match K, hs with
  | .corner, _ => simp [empty] at h
  | .triangle, hs =>
    simp only [empty, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨h1, s0⟩, s1⟩, s2⟩ := h
    have h1 := pairs3_all h1 fun k l => by simp only [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]
    have hB : ∀ k l : Fin 3, 1 ≤ (a k).Q * (a l).Q + (a k).P * (a l).Q + (a l).P * (a k).Q := fun k l => by
      have h3 := cast_le (h1 k l)
      push_cast at h3
      simp only [p_cast, q_cast] at h3
      linarith
    have hst : ∀ k : Fin 3, Nat.beq (a k).p 0 = true ∨ Nat.blt 0x100000000 ((a k).q * (a k).q + (a k).p * (a k).q + (a k).p * (a k).q) = true := fun k => by
      fin_cases k; exacts [s0, s1, s2]
    obtain ⟨k, hk, hk'⟩ := exists_weight hw (x := fun k => (a k).P) (by rw [← hin.hp']; exact hs.1)
    have h4 := (hst k).resolve_left fun h => hk' (by
      show (a k).P = 0
      rw [Param.P, Nat.eq_of_beq_eq_true h]; simp)
    have h4 : 0x100000000 < (a k).q * (a k).q + (a k).p * (a k).q + (a k).p * (a k).q := Nat.le_of_ble_eq_true h4
    have h4 : (0x100000000 : ℝ) < (a k).q * (a k).q + (a k).p * (a k).q + (a k).p * (a k).q := by exact_mod_cast h4
    simp only [p_cast, q_cast] at h4
    have h5 := hw.lt_polar _ hB hk (by linarith)
    have h6 : (mix w fun k => mix w fun l => (a k).Q * (a l).Q + (a k).P * (a l).Q + (a l).P * (a k).Q) = q ^ 2 + 2 * p * q := by
      rw [hin.hp', hin.hq']; unfold mix; ring
    rw [h6] at h5
    linarith [hs.2.2]
  | .gap, hs =>
    obtain ⟨hk0, hs0, hks, _⟩ := hs
    simp only [empty, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨h1, s0⟩, s1⟩, s2⟩ := h
    have h1 := pairs3_all h1 fun k l => by simp only [Nat.mul_comm]
    have hB : ∀ k l : Fin 3, 0 ≤ (1 + (a k).P) * (1 + (a l).P) - 1 - (a k).Q * (a l).Q := fun k l => by
      have h3 := cast_le (h1 k l)
      push_cast at h3
      simp only [p_cast, q_cast] at h3
      linarith
    have hst : ∀ k : Fin 3, Nat.beq (a k).q 0 = true ∨ Nat.blt (0x100000000 + (a k).q * (a k).q) ((0x10000 + (a k).p) * (0x10000 + (a k).p)) = true := fun k => by
      fin_cases k; exacts [s0, s1, s2]
    obtain ⟨k, hk, hk'⟩ := exists_weight hw (x := fun k => (a k).Q) (by rw [← hin.hq']; exact hs0)
    have h4 := (hst k).resolve_left fun h => hk' (by
      show (a k).Q = 0
      rw [Param.Q, Nat.eq_of_beq_eq_true h]; simp)
    have h4 : 0x100000000 + (a k).q * (a k).q < (0x10000 + (a k).p) * (0x10000 + (a k).p) := Nat.le_of_ble_eq_true h4
    have h4 : (0x100000000 : ℝ) + (a k).q * (a k).q < (0x10000 + (a k).p) * (0x10000 + (a k).p) := by exact_mod_cast h4
    simp only [p_cast, q_cast] at h4
    have h5 := hw.lt_polar _ hB hk (by linarith)
    have h6 : (mix w fun k => mix w fun l => (1 + (a k).P) * (1 + (a l).P) - 1 - (a k).Q * (a l).Q) = (1 + p) ^ 2 - 1 - q ^ 2 := by
      have hw2 : w 2 = 1 - w 0 - w 1 := by linarith [hw.sum]
      rw [hin.hp', hin.hq']; simp only [mix, hw2]; ring
    rw [h6] at h5
    linarith

/-! ### The tables -/

lemma middle_sound {a b m : Param} (h : middle a b = some m) : Mid m a b := by
  simp only [middle, Bool.cond_eq_ite] at h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i h1
  rw [Bool.and_eq_true] at h1
  have h2 := Nat.eq_of_beq_eq_true h1.1
  have h3 := Nat.eq_of_beq_eq_true h1.2
  obtain rfl := Option.some.inj h
  have h4 : 2 * ((a.p + b.p) / 2) = a.p + b.p := by omega
  have h5 : 2 * ((a.q + b.q) / 2) = a.q + b.q := by omega
  have h4 : (2 : ℝ) * (((a.p + b.p) / 2 : ℕ) : ℝ) = a.p + b.p := by exact_mod_cast h4
  have h5 : (2 : ℝ) * (((a.q + b.q) / 2 : ℕ) : ℝ) = a.q + b.q := by exact_mod_cast h5
  constructor
  · simp only [Param.P]; linarith
  · simp only [Param.Q]; linarith

/-- **Tables are right**, for every plan. -/
theorem build_sound (hM : Model K p q R ρ t) (n : ℕ) : ∀ (P : Plan) (a₀ a₁ a₂ : Param), Fine p q (LowOf R) (build K n P a₀ a₁ a₂) a₀ a₁ a₂ := by
  have cell : ∀ ls a₀ a₁ a₂, CellFine p q (LowOf R) ⟨a₀, a₁, a₂, lows K n a₀ a₁ a₂ ls⟩ a₀ a₁ a₂ := fun ls a₀ a₁ a₂ => ⟨rfl, rfl, rfl, fun w hw N => lows_sound hM hw n ls N⟩
  intro P
  induction P with
  | stop ls =>
    intro a₀ a₁ a₂
    unfold build
    cases he : empty K a₀ a₁ a₂
    · exact cell ls a₀ a₁ a₂
    · exact empty_sound hM.shape he
  | split ls e l r ihl ihr =>
    intro a₀ a₁ a₂
    unfold build
    cases he : empty K a₀ a₁ a₂
    swap
    · exact empty_sound hM.shape he
    match e with
    | 0 =>
      cases hm : middle a₀ a₁ with
      | none => exact cell ls a₀ a₁ a₂
      | some m => exact ⟨cell ls a₀ a₁ a₂, middle_sound hm, ihl _ _ _, ihr _ _ _⟩
    | 1 =>
      cases hm : middle a₁ a₂ with
      | none => exact cell ls a₀ a₁ a₂
      | some m => exact ⟨cell ls a₀ a₁ a₂, middle_sound hm, ihl _ _ _, ihr _ _ _⟩
    | 2 =>
      cases hm : middle a₂ a₀ with
      | none => exact cell ls a₀ a₁ a₂
      | some m => exact ⟨cell ls a₀ a₁ a₂, middle_sound hm, ihl _ _ _, ihr _ _ _⟩
    | e + 3 =>
      cases hm : middle a₀ a₁ with
      | none => exact cell ls a₀ a₁ a₂
      | some m =>
        cases hd : decide (a₁ = a₂)
        · exact cell ls a₀ a₁ a₂
        · exact ⟨cell ls a₀ a₁ a₂, middle_sound hm, of_decide_eq_true hd, ihl _ _ _, ihr _ _ _⟩

/-- The cells of `cover` contain all shapes. -/
lemma cover_sound (hs : Shape K p q) : ∃ c ∈ cover K, ∃ w, In p q c.1 c.2.1 c.2.2 w := by
  match K, hs with
  | .triangle, ⟨h1, h2, h3⟩ =>
    have hp : p ≤ 3 / 5 := by nlinarith
    have hq : q ≤ 1 - 13 / 19 * p := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos h1 h1, mul_nonneg h1.le (sub_nonneg.2 hp)]
    refine ⟨_, List.mem_cons_self, ![1 - 32 / 19 * p - (q - p), q - p, 32 / 19 * p], ⟨fun k => ?_, ?_⟩, ?_, ?_⟩
    · fin_cases k <;> simp <;> linarith
    · simp
    · simp [mix, Param.P]; ring
    · simp [mix, Param.Q]; ring
  | .corner, ⟨h1, h2, h3⟩ =>
    subst h3
    rcases le_total p (1 / 2) with h | h
    · refine ⟨_, List.mem_cons_self, ![1 - 2 * p, 2 * p, 0], ⟨fun k => ?_, ?_⟩, ?_, ?_⟩
      · fin_cases k <;> simp <;> linarith
      · simp
      · simp [mix, Param.P]; ring
      · simp [mix, Param.Q]; ring
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ![2 - 2 * p, 2 * p - 1, 0], ⟨fun k => ?_, ?_⟩, ?_, ?_⟩
      · fin_cases k <;> simp <;> linarith
      · simp; ring
      · simp [mix, Param.P]; ring
      · simp [mix, Param.Q]; ring
  | .gap, ⟨h1, h2, h3, h4⟩ =>
    have hk : p ≤ 1 := by nlinarith
    have e1 : 109 / 64 * p ≤ q := by
      refine (abs_le.1 (abs_le_of_sq_le_sq ?_ h2.le)).2
      nlinarith
    rcases le_total q (7 / 4 * p) with h | h
    · refine ⟨_, List.mem_cons_self, ![1 - p, 64 / 3 * (7 / 4 * p - q), p - 64 / 3 * (7 / 4 * p - q)], ⟨fun k => ?_, ?_⟩, ?_, ?_⟩
      · fin_cases k <;> simp <;> linarith
      · simp
      · simp [mix, Param.P]; ring
      · simp [mix, Param.Q]; ring
    rcases le_total q (11 / 3 * p) with h' | h'
    · have e2 : q ≤ 23 / 20 + 3 / 5 * p := by
        refine (abs_le.1 (abs_le_of_sq_le_sq ?_ (by linarith))).2
        nlinarith [sq_nonneg (p - 31 / 36)]
      refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ![1 - (p - 3 / 8 * (32 / 23 * (q - 7 / 4 * p))) - 32 / 23 * (q - 7 / 4 * p), p - 3 / 8 * (32 / 23 * (q - 7 / 4 * p)), 32 / 23 * (q - 7 / 4 * p)],
        ⟨fun k => ?_, ?_⟩, ?_, ?_⟩
      · fin_cases k <;> simp <;> linarith
      · simp; ring
      · simp [mix, Param.P]; ring
      · simp [mix, Param.Q]; ring
    · have e2 : q ≤ 1 + p := by
        refine (abs_le.1 (abs_le_of_sq_le_sq ?_ (by linarith))).2
        nlinarith
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ![1 - 8 / 3 * p - (q - 11 / 3 * p), 8 / 3 * p, q - 11 / 3 * p], ⟨fun k => ?_, ?_⟩, ?_, ?_⟩
      · fin_cases k <;> simp <;> linarith
      · simp; ring
      · simp [mix, Param.P]; ring
      · simp [mix, Param.Q]; ring

/-- **The tables are right and contain every shape.** -/
theorem tables_sound (hM : Model K p q R ρ t) (n : ℕ) (ps : List Plan) :
    (∀ r ∈ tables K n ps, Fine p q (LowOf R) r.table r.a₀ r.a₁ r.a₂) ∧ ∃ r ∈ tables K n ps, ∃ w, In p q r.a₀ r.a₁ r.a₂ w := by
  have key : ∀ (cs : List (Param × Param × Param)) (ps : List Plan), (∀ r ∈ tables.go K n cs ps, Fine p q (LowOf R) r.table r.a₀ r.a₁ r.a₂)
      ∧ ∀ c ∈ cs, ∃ r ∈ tables.go K n cs ps, r.a₀ = c.1 ∧ r.a₁ = c.2.1 ∧ r.a₂ = c.2.2 := by
    intro cs
    induction cs with
    | nil => intro ps; simp [tables.go]
    | cons c cs ih =>
      intro ps
      obtain ⟨a₀, a₁, a₂⟩ := c
      obtain ⟨h1, h2⟩ := ih ps.tail
      refine ⟨fun r hr => ?_, fun c hc => ?_⟩
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact build_sound hM n _ _ _ _
        · exact h1 r hr
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
        · obtain ⟨r, hr, h⟩ := h2 c hc
          exact ⟨r, List.mem_cons_of_mem _ hr, h⟩
  obtain ⟨h1, h2⟩ := key (cover K) ps
  refine ⟨h1, ?_⟩
  obtain ⟨c, hc, w, hw⟩ := cover_sound hM.shape
  obtain ⟨r, hr, e0, e1, e2⟩ := h2 c hc
  exact ⟨r, hr, w, by rw [e0, e1, e2]; exact hw⟩

/-- **What a successful check means**: the core loses against greedy. -/
theorem checkCore_sound {σ : Type} {eager : Bool} {src : Job → Source σ Discs} {n : ℕ} {ps : List Plan} {L : Leaf} {F : List Tree} {m : ℕ} {b : Job → List (Begin σ Discs)}
    (h : checkCore eager src K n (tables K n ps) L F m b = true) (hM : Model K p q R ρ t) {v : Fin 3 → LVec} {emb : ℝ → ℝ → ℝ → Disc} (hV : View K p q v emb) :
    ∀ N, L.k ≤ N → N ≤ n → LosesIn v R L N := by
  simp only [checkCore, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := tables_sound hM n ps
  exact goRoots_sound (Low := LowOf R) (Sh := fun a d => ShapeP K (job L F m) a (get d)) (fun a d h => shapeOK_sound h)
    (fun c d₀ d₁ d₂ h h₀ h₁ h₂ hc hw => wins_sound (fits_sound h1) hV h h₀ h₁ h₂ hc hw) _ _ h2 h3 h4

end Check

end Cores

end Malfatti
