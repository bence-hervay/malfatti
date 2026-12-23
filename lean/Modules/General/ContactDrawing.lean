import Modules.General.Gauge
import Modules.General.Rotation
import Modules.Rigidity.Locked
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.FieldSimp

/-!
# The contact graph of a packing as a plane drawing

Turn the plane so that all centres have different abscissae and no side is horizontal or vertical
(`Frame`). Exactly one side `b` then has its normal pointing to the left (after a half turn if necessary).
The contact curves are graphs of affine functions: segments between centres, and rays from a centre to the
side it touches. We put the vertex of side `b` far to the left, those of sides `b + 1` and `b + 2` far to the right,
in this order, and join the sides by a floor (`b`, `b + 1`), (`b + 1`, `b + 2`) and a roof (`b`, `b + 2`).
The result is a `Drawing` (`Frame.drawing`); the non-crossing axioms come from `Packing.gauge_cross`.
-/

namespace Malfatti

open Triangle Variational

namespace Packing

variable {T : Triangle} {n : ℕ}

/-- An affine function with values of opposite signs vanishes in between. -/
lemma affine_zero {g : ℝ → ℝ} (hg : ∃ α β, ∀ s, g s = α + β * s) {s t : ℝ} (hst : s ≠ t)
    (hs : g s < 0) (ht : 0 < g t) : ∃ u, min s t < u ∧ u < max s t ∧ g u = 0 := by
  obtain ⟨α, β, hg⟩ := hg
  have hd : 0 < g t - g s := by linarith
  refine ⟨(g t * s - g s * t) / (g t - g s), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hd]
    rcases lt_or_gt_of_ne hst with h | h
    · rw [min_eq_left h.le]; nlinarith
    · rw [min_eq_right h.le]; nlinarith
  · rw [div_lt_iff₀ hd]
    rcases lt_or_gt_of_ne hst with h | h
    · rw [max_eq_right h.le]; nlinarith
    · rw [max_eq_left h.le]; nlinarith
  · rw [hg, hg, hg]
    have : α + β * t - (α + β * s) ≠ 0 := by rw [← hg, ← hg]; exact hd.ne'
    field_simp
    ring

/-- The centre of disc `i`. -/
def ctr (P : Packing T n) (i : Fin n) : ℝ × ℝ := (P.disc i).centre

/-- A direction `d` (the new horizontal axis) in general position for the packing `P`, and bounds `M`, `K` for the
picture. -/
structure Frame (P : Packing T n) where
  /-- The new horizontal axis (not normalised). -/
  d : ℝ × ℝ
  /-- The side whose normal points to the left. -/
  b : Fin 3
  /-- All centres are strictly between the abscissae `-M` and `M`. -/
  M : ℝ
  /-- All curves stay strictly between the heights `-K` and `K`. -/
  K : ℝ
  M_pos : 0 < M
  K_pos : 0 < K
  r_pos : ∀ i, 0 < (P.disc i).r
  ctr_ne : ∀ i j, i ≠ j → dot d (P.ctr i) ≠ dot d (P.ctr j)
  left : dot d (T.normal b) < 0
  right₁ : 0 < dot d (T.normal (b + 1))
  right₂ : 0 < dot d (T.normal (b + 2))
  ctr_lt : ∀ i, -M < dot d (P.ctr i) ∧ dot d (P.ctr i) < M
  /-- At abscissa `M` the rays to side `b + 1` are below the rays to side `b + 2`. -/
  sides_lt : ∀ i j,
    cross d (P.ctr i) + cross d (T.normal (b + 1)) / dot d (T.normal (b + 1)) * (M - dot d (P.ctr i)) <
    cross d (P.ctr j) + cross d (T.normal (b + 2)) / dot d (T.normal (b + 2)) * (M - dot d (P.ctr j))
  bound : ∀ i q s, -M ≤ s → s ≤ M + 1 →
    |cross d (P.ctr i) + cross d (P.dirVec i q) / dot d (P.dirVec i q) * (s - dot d (P.ctr i))| < K

namespace Frame

variable {P : Packing T n} (F : Frame P)

lemma d_sq : 0 < F.d.1 ^ 2 + F.d.2 ^ 2 := by
  by_contra h
  have h1 : F.d.1 = 0 := by nlinarith [sq_nonneg F.d.1, sq_nonneg F.d.2]
  have h2 : F.d.2 = 0 := by nlinarith [sq_nonneg F.d.1, sq_nonneg F.d.2]
  have := F.left
  simp [dot, h1, h2] at this

/-- The point with given coordinates in the turned plane. -/
noncomputable def pt (s h : ℝ) : ℝ × ℝ :=
  ((F.d.1 * s - F.d.2 * h) / (F.d.1 ^ 2 + F.d.2 ^ 2), (F.d.2 * s + F.d.1 * h) / (F.d.1 ^ 2 + F.d.2 ^ 2))

/-- Slope of the contact curve from disc `i` to node `q`. -/
noncomputable def slope (i : Fin n) (q : Node n) : ℝ := cross F.d (P.dirVec i q) / dot F.d (P.dirVec i q)

/-- Height of the contact curve from disc `i` to node `q`. -/
noncomputable def line (i : Fin n) (q : Node n) (s : ℝ) : ℝ :=
  cross F.d (P.ctr i) + F.slope i q * (s - dot F.d (P.ctr i))

lemma side_cases (s : Fin 3) : s = F.b ∨ s = F.b + 1 ∨ s = F.b + 2 := by
  generalize F.b = b; revert s b; decide

/-- Abscissa of a node. -/
noncomputable def nx : Node n → ℝ
  | .inl s => if s = F.b then -F.M else if s = F.b + 1 then F.M else F.M + 1
  | .inr i => dot F.d (P.ctr i)

/-- Ordinate of a node. -/
noncomputable def ny : Node n → ℝ
  | .inl _ => -F.K
  | .inr i => cross F.d (P.ctr i)

lemma nx_b : F.nx (.inl F.b) = -F.M := by simp [nx]
lemma nx_b1 : F.nx (.inl (F.b + 1)) = F.M := by
  have : F.b + 1 ≠ F.b := by generalize F.b = b; revert b; decide
  simp [nx, this]
lemma nx_b2 : F.nx (.inl (F.b + 2)) = F.M + 1 := by
  have h1 : F.b + 2 ≠ F.b := by generalize F.b = b; revert b; decide
  have h2 : F.b + 2 ≠ F.b + 1 := by generalize F.b = b; revert b; decide
  simp [nx, h1, h2]

lemma dirVec_ne (i : Fin n) {q : Node n} (hq : q ≠ .inr i) : dot F.d (P.dirVec i q) ≠ 0 := by
  rcases q with s | j
  · rcases F.side_cases s with rfl | rfl | rfl
    · exact F.left.ne
    · exact F.right₁.ne'
    · exact F.right₂.ne'
  · have := F.ctr_ne j i (fun h => hq (by rw [h]))
    simp only [dirVec, dot, ctr, Disc.centre] at *
    intro h; exact this (by linarith)

/-- Which side of the centre of `i` a node lies on is read off from `dirVec`. -/
lemma nx_lt_iff (i : Fin n) (q : Node n) : F.nx (.inr i) < F.nx q ↔ 0 < dot F.d (P.dirVec i q) := by
  have hi := F.ctr_lt i
  rcases q with s | j
  · rcases F.side_cases s with rfl | rfl | rfl
    · rw [nx_b]; simp only [nx, dirVec]
      exact ⟨fun h => absurd h (by linarith [hi.1]), fun h => absurd h (by linarith [F.left])⟩
    · rw [nx_b1]; simp only [nx, dirVec]
      exact ⟨fun _ => F.right₁, fun _ => hi.2⟩
    · rw [nx_b2]; simp only [nx, dirVec]
      exact ⟨fun _ => F.right₂, fun _ => by linarith [hi.2]⟩
  · simp only [nx, dirVec, dot, ctr, Disc.centre]
    constructor <;> intro h <;> linarith

lemma line_self (i : Fin n) (q : Node n) : F.line i q (F.nx (.inr i)) = F.ny (.inr i) := by
  simp [line, nx, ny]

lemma line_disc {i j : Fin n} (hij : i ≠ j) : F.line i (.inr j) (F.nx (.inr j)) = F.ny (.inr j) := by
  have h := F.dirVec_ne i (q := .inr j) (fun h => hij (Sum.inr_injective h).symm)
  simp only [line, slope, nx, ny]
  have e : dot F.d (P.ctr j) - dot F.d (P.ctr i) = dot F.d (P.dirVec i (.inr j)) := by
    simp only [dirVec, dot, ctr, Disc.centre]; ring
  rw [e, div_mul_cancel₀ _ h]
  simp only [dirVec, cross, ctr, Disc.centre]; ring

lemma line_symm {i j : Fin n} (hij : i ≠ j) (s : ℝ) : F.line i (.inr j) s = F.line j (.inr i) s := by
  have h1 := F.dirVec_ne i (q := .inr j) (fun h => hij (Sum.inr_injective h).symm)
  have h2 := F.dirVec_ne j (q := .inr i) (fun h => hij (Sum.inr_injective h))
  have e1 : F.slope i (.inr j) = F.slope j (.inr i) := by
    simp only [slope]
    rw [div_eq_div_iff h1 h2]
    simp only [dirVec, cross, dot]; ring
  have e2 := F.line_disc hij
  simp only [line, nx, ny] at *
  rw [← e1]; linarith

lemma line_bound (i : Fin n) (q : Node n) {s : ℝ} (h1 : -F.M ≤ s) (h2 : s ≤ F.M + 1) :
    -F.K < F.line i q s ∧ F.line i q s < F.K := abs_lt.1 (F.bound i q s h1 h2)

lemma ctr_bound (i : Fin n) : -F.K < F.ny (.inr i) ∧ F.ny (.inr i) < F.K := by
  rw [← F.line_self i (.inl 0)]
  exact F.line_bound _ _ (F.ctr_lt i).1.le (by simp only [nx]; linarith [(F.ctr_lt i).2])

lemma nx_range (v : Node n) : -F.M ≤ F.nx v ∧ F.nx v ≤ F.M + 1 := by
  have hM := F.M_pos
  rcases v with s | i
  · rcases F.side_cases s with rfl | rfl | rfl
    · rw [nx_b]; constructor <;> linarith
    · rw [nx_b1]; constructor <;> linarith
    · rw [nx_b2]; constructor <;> linarith
  · have := F.ctr_lt i; simp only [nx]; constructor <;> linarith [this.1, this.2]

/-! ### Points of a contact curve -/

lemma pt_sub (i : Fin n) {q : Node n} (hq : q ≠ .inr i) (s : ℝ) :
    let τ := (s - dot F.d (P.ctr i)) / dot F.d (P.dirVec i q)
    (F.pt s (F.line i q s)).1 - (P.disc i).x = τ * (P.dirVec i q).1 ∧
    (F.pt s (F.line i q s)).2 - (P.disc i).y = τ * (P.dirVec i q).2 := by
  have h := F.dirVec_ne i hq
  have hd := F.d_sq.ne'
  have hs : s = dot F.d (P.ctr i) + (s - dot F.d (P.ctr i)) / dot F.d (P.dirVec i q) * dot F.d (P.dirVec i q) := by
    rw [div_mul_cancel₀ _ h]; ring
  have hl : F.line i q s = cross F.d (P.ctr i)
      + (s - dot F.d (P.ctr i)) / dot F.d (P.dirVec i q) * cross F.d (P.dirVec i q) := by
    simp only [line, slope]; ring
  intro τ
  rw [show (s - dot F.d (P.ctr i)) / dot F.d (P.dirVec i q) = τ from rfl] at hs hl
  rw [hl]
  simp only [pt]
  constructor
  · rw [div_sub' hd, div_eq_iff hd]
    rw [hs]; simp only [dot, cross, ctr, Disc.centre]; ring
  · rw [div_sub' hd, div_eq_iff hd]
    rw [hs]; simp only [dot, cross, ctr, Disc.centre]; ring

/-- **Along a contact curve the two gauges add up to `0`.** -/
lemma gauge_line {i : Fin n} {q : Node n} (ha : P.Adj (.inr i) q) {s : ℝ}
    (hs : (F.nx (.inr i) < s ∧ s < F.nx q) ∨ (F.nx q < s ∧ s < F.nx (.inr i))) :
    P.gauge (.inr i) (F.pt s (F.line i q s)) + P.gauge q (F.pt s (F.line i q s)) = 0 := by
  have hq : q ≠ .inr i := ha.ne.symm
  have h := F.dirVec_ne i hq
  obtain ⟨e1, e2⟩ := F.pt_sub i hq s
  set τ := (s - dot F.d (P.ctr i)) / dot F.d (P.dirVec i q) with hτ
  set p := F.pt s (F.line i q s)
  -- the parameter is positive, and less than `1` for a disc
  have hτ0 : 0 < τ := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (sub_pos.2 h1) ((F.nx_lt_iff i q).1 (h1.trans h2))
    · refine div_pos_of_neg_of_neg (sub_neg.2 h2) (lt_of_le_of_ne ?_ h)
      exact not_lt.1 fun hc => (h1.trans h2).asymm ((F.nx_lt_iff i q).2 hc)
  have hl := dirLen_pos F.r_pos i q
  have hsq := dirVec_sq ha
  have hdi : P.cdist i p = τ * P.dirLen i q := by
    unfold cdist
    rw [e1, e2, show (τ * (P.dirVec i q).1) ^ 2 + (τ * (P.dirVec i q).2) ^ 2 = (τ * P.dirLen i q) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, ← hsq]; ring, Real.sqrt_sq (by positivity)]
  rcases q with k | j
  · have ht : TouchesSide T (P.disc i) k := ha
    have hu := normal_sq T k
    simp only [TouchesSide, dot, Disc.centre] at ht
    simp only [dirVec, dirLen] at e1 e2 hdi
    simp only [gauge, hdi, dot]
    have : (T.normal k).1 * (p.1 - (P.disc i).x) + (T.normal k).2 * (p.2 - (P.disc i).y) = τ := by
      rw [e1, e2]; linear_combination τ * hu
    linarith
  · have hτ1 : τ < 1 := by
      have e : dot F.d (P.dirVec i (.inr j)) = F.nx (.inr j) - F.nx (.inr i) := by
        simp only [dirVec, dot, nx, ctr, Disc.centre]; ring
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hτ, div_lt_one (by rw [e]; linarith), e]; simp only [nx] at *; linarith
      · rw [hτ, div_lt_one_of_neg (by rw [e]; linarith), e]; simp only [nx] at *; linarith
    have hdj : P.cdist j p = (1 - τ) * P.dirLen i (.inr j) := by
      unfold cdist
      have f1 : p.1 - (P.disc j).x = -((1 - τ) * (P.dirVec i (.inr j)).1) := by
        simp only [dirVec] at e1 ⊢; linarith
      have f2 : p.2 - (P.disc j).y = -((1 - τ) * (P.dirVec i (.inr j)).2) := by
        simp only [dirVec] at e2 ⊢; linarith
      rw [f1, f2, show (-((1 - τ) * (P.dirVec i (.inr j)).1)) ^ 2 + (-((1 - τ) * (P.dirVec i (.inr j)).2)) ^ 2
        = ((1 - τ) * P.dirLen i (.inr j)) ^ 2 by rw [mul_pow, ← hsq]; ring,
        Real.sqrt_sq (mul_nonneg (by linarith) hl.le)]
    simp only [gauge, hdi, hdj, dirLen]; ring

lemma dot_pt (s h : ℝ) : dot F.d (F.pt s h) = s := by
  have := F.d_sq.ne'
  simp only [dot, pt]; field_simp; ring

lemma cross_pt (s h : ℝ) : cross F.d (F.pt s h) = h := by
  have := F.d_sq.ne'
  simp only [cross, pt]; field_simp; ring

/-- A point with an abscissa different from that of `c_i` is not `c_i`. -/
lemma cdist_pos {i : Fin n} {s h : ℝ} (hs : s ≠ F.nx (.inr i)) : 0 < P.cdist i (F.pt s h) := by
  refine lt_of_le_of_ne (P.cdist_nonneg _ _) fun h0 => hs ?_
  have h2 := P.cdist_sq i (F.pt s h)
  rw [← h0] at h2
  have h3 : (F.pt s h).1 = (P.disc i).x := by
    nlinarith [sq_nonneg ((F.pt s h).1 - (P.disc i).x), sq_nonneg ((F.pt s h).2 - (P.disc i).y)]
  have h4 : (F.pt s h).2 = (P.disc i).y := by
    nlinarith [sq_nonneg ((F.pt s h).1 - (P.disc i).x), sq_nonneg ((F.pt s h).2 - (P.disc i).y)]
  have h5 := F.dot_pt s h
  simp only [dot, h3, h4] at h5
  simp only [nx, dot, ctr, Disc.centre, h5]

lemma pt_ctr (i : Fin n) : F.pt (F.nx (.inr i)) (F.ny (.inr i)) = P.ctr i := by
  have := F.d_sq.ne'
  ext
  · simp only [pt, nx, ny, dot, cross]; field_simp; ring
  · simp only [pt, nx, ny, dot, cross]; field_simp; ring

end Frame

end Packing

end Malfatti
