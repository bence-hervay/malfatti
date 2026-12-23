import Modules.Basic.Disc
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Lorentz vectors, and the discs below one gap

**Lorentz vectors.** The disc with centre `c` and radius `r` becomes the vector
`(c / r, 1 / r, (|c|² - r²) / r)` and the half-plane `⟪n, p⟫ ≤ h` becomes `(n, 0, 2 h)`. For the product
`ip v w = v₀ w₀ + v₁ w₁ - (v₂ w₃ + v₃ w₂) / 2` one has

* `ip v v = 1` for discs and (unit) half-planes;
* two discs do not overlap iff `ip v w ≤ -1`, and touch iff `ip v w = -1` (`ip_ofDisc_le_iff`,
  `ip_ofDisc_eq_iff`); the same holds for a disc and a half-plane that contains it (`ip_ofSide_le_iff`,
  `ip_ofSide_eq_iff`).

So everything about contacts is linear in each argument.

**Gaps.** A `TriGap` is the gap between three mutually touching nodes `v 0, v 1, v 2`, together with the
vector `o` of the circle through the three contact points (orthogonal to the three nodes). Its inscribed
disc is `child = v 0 + v 1 + v 2 + 2 o`. The child splits the gap into three smaller ones:
`sub i` replaces node `i` by the child. `below p` follows a list `p` of such steps.

**Results**, all for a `Valid` gap (the Gram matrix is as described):
* `Outside.below`: finitely many linear inequalities on a vector `u` that make
  `ip u d ≤ -c` for *every* disc `d` below the gap. They are inherited by the three smaller gaps.
* `Valid.below_ne`: two different discs below a gap do not overlap.
* `Valid.eq_child_or_opposite`: only two vectors touch all three nodes, the child and
  `opposite = v 0 + v 1 + v 2 - 2 o`. For the gap `sub i` the opposite is the old node `i`
  (`opposite_sub`), so a *new* disc touching the three nodes is the child.
-/

namespace Malfatti

/-- Lorentz vectors: `(c / r, 1 / r, (|c|² - r²) / r)` for a disc, `(n, 0, 2 h)` for `⟪n, p⟫ ≤ h`. -/
abbrev LVec := Fin 4 → ℝ

namespace LVec

/-! ### The Lorentz product -/

/-- The Lorentz product. It is `1` on a disc with itself and `-1` on touching discs. -/
noncomputable def ip (v w : LVec) : ℝ := v 0 * w 0 + v 1 * w 1 - (v 2 * w 3 + v 3 * w 2) / 2

lemma ip_comm (v w : LVec) : ip v w = ip w v := by unfold ip; ring

lemma ip_add_left (u v w : LVec) : ip (u + v) w = ip u w + ip v w := by
  simp only [ip, Pi.add_apply]; ring

lemma ip_add_right (u v w : LVec) : ip u (v + w) = ip u v + ip u w := by
  simp only [ip, Pi.add_apply]; ring

lemma ip_sub_left (u v w : LVec) : ip (u - v) w = ip u w - ip v w := by
  simp only [ip, Pi.sub_apply]; ring

lemma ip_neg_left (v w : LVec) : ip (-v) w = -ip v w := by
  simp only [ip, Pi.neg_apply]; ring

lemma ip_neg_right (v w : LVec) : ip v (-w) = -ip v w := by
  simp only [ip, Pi.neg_apply]; ring

lemma ip_smul_left (a : ℝ) (v w : LVec) : ip (a • v) w = a * ip v w := by
  simp only [ip, Pi.smul_apply, smul_eq_mul]; ring

lemma ip_smul_right (a : ℝ) (v w : LVec) : ip v (a • w) = a * ip v w := by
  simp only [ip, Pi.smul_apply, smul_eq_mul]; ring

/-! ### Discs and half-planes as vectors -/

/-- The vector of a disc (of non-zero radius). -/
noncomputable def ofDisc (D : Disc) : LVec :=
  ![D.x / D.r, D.y / D.r, 1 / D.r, (D.x ^ 2 + D.y ^ 2 - D.r ^ 2) / D.r]

/-- The vector of the half-plane `⟪n, p⟫ ≤ h`. -/
def ofSide (n : ℝ × ℝ) (h : ℝ) : LVec := ![n.1, n.2, 0, 2 * h]

/-- The disc of a vector with positive curvature `v 2`. -/
noncomputable def toDisc (v : LVec) : Disc := ⟨v 0 / v 2, v 1 / v 2, 1 / v 2⟩

lemma ofDisc_curv (D : Disc) : ofDisc D 2 = 1 / D.r := rfl

lemma toDisc_ofDisc {D : Disc} (hD : 0 < D.r) : toDisc (ofDisc D) = D := by
  obtain ⟨x, y, r⟩ := D
  have h : r ≠ 0 := ne_of_gt hD
  simp only [toDisc, ofDisc, Disc.mk.injEq, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

lemma toDisc_r_pos {v : LVec} (h : 0 < v 2) : 0 < (toDisc v).r := one_div_pos.2 h

lemma ofDisc_toDisc {v : LVec} (h1 : ip v v = 1) (h : 0 < v 2) : ofDisc (toDisc v) = v := by
  have h0 : v 2 ≠ 0 := h.ne'
  have e : v 0 ^ 2 + v 1 ^ 2 - 1 = v 2 * v 3 := by unfold ip at h1; linarith
  funext k
  fin_cases k
  · simp [ofDisc, toDisc, h0]
  · simp [ofDisc, toDisc, h0]
  · simp [ofDisc, toDisc]
  · show ((v 0 / v 2) ^ 2 + (v 1 / v 2) ^ 2 - (1 / v 2) ^ 2) / (1 / v 2) = v 3
    field_simp
    linarith

lemma ofDisc_injective {D E : Disc} (hD : 0 < D.r) (hE : 0 < E.r) (h : ofDisc D = ofDisc E) :
    D = E := by rw [← toDisc_ofDisc hD, h, toDisc_ofDisc hE]

lemma ip_ofDisc (D E : Disc) (hD : 0 < D.r) (hE : 0 < E.r) :
    ip (ofDisc D) (ofDisc E)
      = (D.r ^ 2 + E.r ^ 2 - ((D.x - E.x) ^ 2 + (D.y - E.y) ^ 2)) / (2 * D.r * E.r) := by
  have h1 := hD.ne'
  have h2 := hE.ne'
  simp only [ip, ofDisc, Matrix.cons_val]
  field_simp
  ring

lemma ip_ofDisc_self {D : Disc} (hD : 0 < D.r) : ip (ofDisc D) (ofDisc D) = 1 := by
  have h1 := hD.ne'
  rw [ip_ofDisc D D hD hD]; field_simp; ring

/-- Two discs do not overlap iff the product of their vectors is at most `-1`. -/
lemma ip_ofDisc_le_iff {D E : Disc} (hD : 0 < D.r) (hE : 0 < E.r) :
    ip (ofDisc D) (ofDisc E) ≤ -1 ↔ D.NoOverlap E := by
  rw [ip_ofDisc D E hD hE, div_le_iff₀ (by positivity)]
  unfold Disc.NoOverlap
  constructor <;> intro h <;> linarith

/-- Two discs touch iff the product of their vectors is `-1`. -/
lemma ip_ofDisc_eq_iff {D E : Disc} (hD : 0 < D.r) (hE : 0 < E.r) :
    ip (ofDisc D) (ofDisc E) = -1 ↔ (D.r + E.r) ^ 2 = (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2 := by
  rw [ip_ofDisc D E hD hE, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

lemma ip_ofSide_ofDisc (n : ℝ × ℝ) (h : ℝ) {D : Disc} (hD : 0 < D.r) :
    ip (ofSide n h) (ofDisc D) = (dot n D.centre - h) / D.r := by
  have h1 := hD.ne'
  simp only [ip, ofSide, ofDisc, Matrix.cons_val, dot, Disc.centre]
  field_simp
  ring

lemma ip_ofSide_ofSide (n m : ℝ × ℝ) (h k : ℝ) : ip (ofSide n h) (ofSide m k) = dot n m := by
  simp [ip, ofSide, dot]

/-- A disc lies in the half-plane `⟪n, p⟫ ≤ h` iff the product of the vectors is at most `-1`. -/
lemma ip_ofSide_le_iff (n : ℝ × ℝ) (h : ℝ) {D : Disc} (hD : 0 < D.r) :
    ip (ofSide n h) (ofDisc D) ≤ -1 ↔ dot n D.centre + D.r ≤ h := by
  rw [ip_ofSide_ofDisc n h hD, div_le_iff₀ hD]
  constructor <;> intro h <;> linarith

/-- A disc touches the line `⟪n, p⟫ = h` from inside iff the product of the vectors is `-1`. -/
lemma ip_ofSide_eq_iff (n : ℝ × ℝ) (h : ℝ) {D : Disc} (hD : 0 < D.r) :
    ip (ofSide n h) (ofDisc D) = -1 ↔ dot n D.centre + D.r = h := by
  rw [ip_ofSide_ofDisc n h hD, div_eq_iff hD.ne']
  constructor <;> intro h <;> linarith

end LVec

open LVec

/-! ### Gaps between three mutually touching nodes -/

/-- The gap between the mutually touching nodes `v 0, v 1, v 2`; `o` is the vector of the circle through
their three contact points. -/
structure TriGap where
  /-- The three nodes (discs or sides). -/
  v : Fin 3 → LVec
  /-- The circle through the three contact points. -/
  o : LVec

namespace TriGap

variable (G : TriGap)

/-- The disc inscribed in the gap. -/
def child : LVec := G.v 0 + G.v 1 + G.v 2 + G.o + G.o

/-- The other vector that touches the three nodes. -/
def opposite : LVec := G.v 0 + G.v 1 + G.v 2 - G.o - G.o

/-- The gap in which node `i` is replaced by the child. -/
def sub (i : Fin 3) : TriGap := ⟨Function.update G.v i G.child, G.o + G.v (i + 1) + G.v (i + 2)⟩

/-- The gap reached by replacing the nodes in the list `p` one after the other. -/
def below (p : List (Fin 3)) : TriGap := p.foldl sub G

@[simp] lemma below_nil : G.below [] = G := rfl
@[simp] lemma below_cons (i : Fin 3) (p : List (Fin 3)) : G.below (i :: p) = (G.sub i).below p := rfl

lemma below_concat (p : List (Fin 3)) (i : Fin 3) : G.below (p ++ [i]) = (G.below p).sub i := by
  simp [below]

lemma sub_v_self (i : Fin 3) : (G.sub i).v i = G.child := by simp [sub]

lemma sub_v_of_ne {i j : Fin 3} (h : j ≠ i) : (G.sub i).v j = G.v j := by simp [sub, h]

/-- The opposite of the `i`-th smaller gap is the node that was replaced. -/
lemma opposite_sub (i : Fin 3) : (G.sub i).opposite = G.v i := by
  funext k
  fin_cases i <;> simp [sub, opposite, child] <;> ring

/-- The Gram matrix of a gap: nodes are unit vectors that touch each other, the dual circle `o` is a unit
vector orthogonal to them. The curvatures say that `o` is a disc and the nodes are discs or lines. -/
structure Valid : Prop where
  self : ∀ i, ip (G.v i) (G.v i) = 1
  touch : ∀ i j, i ≠ j → ip (G.v i) (G.v j) = -1
  orth : ∀ i, ip (G.v i) G.o = 0
  dual : ip G.o G.o = 1
  curv_nonneg : ∀ i, 0 ≤ G.v i 2
  curv_pos : 0 < G.o 2

variable {G}

/-- The Gram matrix entry by entry, in the form `simp` uses. -/
lemma Valid.gram (h : G.Valid) :
    (ip (G.v 0) (G.v 0) = 1 ∧ ip (G.v 1) (G.v 1) = 1 ∧ ip (G.v 2) (G.v 2) = 1 ∧ ip G.o G.o = 1) ∧
    (ip (G.v 0) (G.v 1) = -1 ∧ ip (G.v 1) (G.v 0) = -1 ∧ ip (G.v 0) (G.v 2) = -1 ∧
      ip (G.v 2) (G.v 0) = -1 ∧ ip (G.v 1) (G.v 2) = -1 ∧ ip (G.v 2) (G.v 1) = -1) ∧
    (ip (G.v 0) G.o = 0 ∧ ip (G.v 1) G.o = 0 ∧ ip (G.v 2) G.o = 0 ∧
      ip G.o (G.v 0) = 0 ∧ ip G.o (G.v 1) = 0 ∧ ip G.o (G.v 2) = 0) := by
  refine ⟨⟨h.self 0, h.self 1, h.self 2, h.dual⟩,
    ⟨h.touch 0 1 (by decide), h.touch 1 0 (by decide), h.touch 0 2 (by decide),
      h.touch 2 0 (by decide), h.touch 1 2 (by decide), h.touch 2 1 (by decide)⟩,
    ⟨h.orth 0, h.orth 1, h.orth 2, ?_, ?_, ?_⟩⟩ <;> rw [ip_comm] <;> exact h.orth _

lemma Valid.child_self (h : G.Valid) : ip G.child G.child = 1 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4, b5, b6⟩, c1, c2, c3, c4, c5, c6⟩ := h.gram
  simp only [child, ip_add_left, ip_add_right, *]; norm_num

lemma Valid.child_touch (h : G.Valid) (i : Fin 3) : ip G.child (G.v i) = -1 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4, b5, b6⟩, c1, c2, c3, c4, c5, c6⟩ := h.gram
  fin_cases i <;> simp only [child, ip_add_left, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, *] <;>
    norm_num

lemma Valid.child_curv_pos (h : G.Valid) : 0 < G.child 2 := by
  have h0 := h.curv_nonneg 0
  have h1 := h.curv_nonneg 1
  have h2 := h.curv_nonneg 2
  have h3 := h.curv_pos
  simp only [child, Pi.add_apply]
  linarith

/-- The three smaller gaps are again gaps between mutually touching nodes. -/
lemma Valid.sub (h : G.Valid) (i : Fin 3) : (G.sub i).Valid where
  self j := by
    by_cases hj : j = i
    · subst hj; rw [sub_v_self]; exact h.child_self
    · rw [sub_v_of_ne G hj]; exact h.self j
  touch j k hjk := by
    by_cases hj : j = i
    · subst hj; rw [sub_v_self, sub_v_of_ne G hjk.symm]; exact h.child_touch k
    · by_cases hk : k = i
      · subst hk; rw [sub_v_self, sub_v_of_ne G hj, ip_comm]; exact h.child_touch j
      · rw [sub_v_of_ne G hj, sub_v_of_ne G hk]; exact h.touch j k hjk
  orth j := by
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4, b5, b6⟩, c1, c2, c3, c4, c5, c6⟩ := h.gram
    fin_cases i <;> fin_cases j <;>
      simp [TriGap.sub, child, ip_add_left, ip_add_right, *]
  dual := by
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4, b5, b6⟩, c1, c2, c3, c4, c5, c6⟩ := h.gram
    fin_cases i <;> simp [TriGap.sub, ip_add_left, ip_add_right, *]
  curv_nonneg j := by
    by_cases hj : j = i
    · subst hj; rw [sub_v_self]; exact h.child_curv_pos.le
    · rw [sub_v_of_ne G hj]; exact h.curv_nonneg j
  curv_pos := by
    have h1 := h.curv_nonneg (i + 1)
    have h2 := h.curv_nonneg (i + 2)
    have h3 := h.curv_pos
    simp only [TriGap.sub, Pi.add_apply]
    linarith

lemma Valid.below (h : G.Valid) (p : List (Fin 3)) : (G.below p).Valid := by
  induction p generalizing G with
  | nil => exact h
  | cons i p ih => exact ih (h.sub i)

/-! ### Linear inequalities for all discs below a gap -/

/-- Conditions on a vector `u` that force `ip u d ≤ -c` for all discs `d` below the gap `G`. With `c = 1`
and `u` a disc, a side or a separating line, this says that everything below `G` lies outside `u`. -/
structure Outside (c : ℝ) (u : LVec) (G : TriGap) : Prop where
  pair : ∀ i j, i ≠ j → ip u (G.v i) + ip u (G.v j) ≤ 0
  dual : ip u G.o ≤ 0
  child : ip u G.child ≤ -c

/-- The conditions pass to the three smaller gaps: every new quantity is a sum of old ones. -/
lemma Outside.sub {c : ℝ} {u : LVec} (h : Outside c u G) (i : Fin 3) : Outside c u (G.sub i) := by
  have h01 := h.pair 0 1 (by decide)
  have h02 := h.pair 0 2 (by decide)
  have h12 := h.pair 1 2 (by decide)
  have ho := h.dual
  have hc := h.child
  simp only [TriGap.child, ip_add_right] at hc
  refine ⟨fun j k hjk => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | skip
    all_goals simp [TriGap.sub, TriGap.child, ip_add_right]; linarith
  · fin_cases i <;> simp [TriGap.sub, ip_add_right] <;> linarith
  · fin_cases i <;> simp [TriGap.sub, TriGap.child, ip_add_right] <;> linarith

/-- A vector outside a gap has product at most `-c` with every disc below the gap. -/
lemma Outside.below {c : ℝ} {u : LVec} (h : Outside c u G) (p : List (Fin 3)) :
    ip u (G.below p).child ≤ -c := by
  induction p generalizing G with
  | nil => exact h.child
  | cons i p ih => exact ih (h.sub i)

/-- The nodes of a gap are outside it. -/
lemma Valid.outside_node (h : G.Valid) (i : Fin 3) : Outside 1 (G.v i) G := by
  refine ⟨fun j k hjk => ?_, (h.orth i).le, ?_⟩
  · by_cases hj : i = j
    · subst hj; rw [h.self, h.touch i k hjk]; norm_num
    · rw [h.touch i j hj]
      by_cases hk : i = k
      · subst hk; rw [h.self]; norm_num
      · rw [h.touch i k hk]; norm_num
  · rw [ip_comm, h.child_touch]

/-- Every disc below a gap lies well inside the dual circle `o` of the gap. -/
lemma Valid.two_le_dual (h : G.Valid) (p : List (Fin 3)) : 2 ≤ ip G.o (G.below p).child := by
  obtain ⟨⟨a1, a2, a3, a4⟩, -, c1, c2, c3, c4, c5, c6⟩ := h.gram
  have ho : ∀ i, ip G.o (G.v i) = 0 := fun i => by rw [ip_comm]; exact h.orth i
  have := Outside.below (G := G) (c := 2) (u := -G.o)
    ⟨fun i j _ => by simp [ip_neg_left, ho], by rw [ip_neg_left, a4]; norm_num,
      by simp only [ip_neg_left, child, ip_add_right, *]; norm_num⟩ p
  rw [ip_neg_left] at this
  linarith

/-- **Discs in different parts of a gap do not overlap.** A disc `d` below `sub i` is outside the nodes of
`sub i` and inside its dual circle. These four products determine all products of `d` with the nodes and
the dual circle of `sub j`, and they show that `d` is outside `sub j`. -/
lemma Valid.sub_ne (h : G.Valid) {i j : Fin 3} (hij : i ≠ j) (p q : List (Fin 3)) :
    ip ((G.sub i).below p).child ((G.sub j).below q).child ≤ -1 := by
  have hnode : ∀ k, ip ((G.sub i).below p).child ((G.sub i).v k) ≤ -1 := fun k => by
    rw [ip_comm]; exact ((h.sub i).outside_node k).below p
  have hdual : 2 ≤ ip ((G.sub i).below p).child (G.sub i).o := by
    rw [ip_comm]; exact (h.sub i).two_le_dual p
  generalize ((G.sub i).below p).child = d at hnode hdual
  have h0 := hnode 0
  have h1 := hnode 1
  have h2 := hnode 2
  refine Outside.below ⟨fun k l hkl => ?_, ?_, ?_⟩ q
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals
      simp [TriGap.sub, child, ip_add_right] at h0 h1 h2 hdual
      fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | skip
    all_goals simp [TriGap.sub, child, ip_add_right]; linarith
  all_goals
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals
      simp [TriGap.sub, child, ip_add_right] at h0 h1 h2 hdual ⊢
      linarith

/-- **Two different discs below a gap do not overlap.** -/
theorem Valid.below_ne (h : G.Valid) {p q : List (Fin 3)} (hpq : p ≠ q) :
    ip (G.below p).child (G.below q).child ≤ -1 := by
  induction p generalizing G q with
  | nil =>
    cases q with
    | nil => exact absurd rfl hpq
    | cons j q =>
      have := ((h.sub j).outside_node j).below q
      rwa [sub_v_self] at this
  | cons i p ih =>
    cases q with
    | nil =>
      have := ((h.sub i).outside_node i).below p
      rw [ip_comm]; rwa [sub_v_self] at this
    | cons j q =>
      by_cases hij : i = j
      · subst hij; exact ih (h.sub i) fun hp => hpq (by rw [hp])
      · exact h.sub_ne hij p q

/-! ### The discs that touch the three nodes -/

/-- The nodes and the dual circle of a gap span the space: a vector orthogonal to all four is `0`. Their
matrix has a right inverse, made of the dual basis `-(v 1 + v 2) / 2`, …, `o`. -/
lemma Valid.eq_zero (h : G.Valid) {f : LVec} (hf : ∀ i, ip (G.v i) f = 0) (ho : ip G.o f = 0) :
    f = 0 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4, b5, b6⟩, c1, c2, c3, c4, c5, c6⟩ := h.gram
  -- `J w` is the vector with `ip v w = ∑ k, v k * J w k`
  let J : LVec → LVec := fun w => ![w 0, w 1, -(w 3) / 2, -(w 2) / 2]
  have hJ : ∀ v w : LVec, ∑ k, v k * J w k = ip v w := fun v w => by
    simp [J, Fin.sum_univ_four, ip]; ring
  let M : Fin 4 → LVec := ![G.v 0, G.v 1, G.v 2, G.o]
  let N : Fin 4 → LVec := ![-((1 / 2 : ℝ) • (G.v 1 + G.v 2)), -((1 / 2 : ℝ) • (G.v 0 + G.v 2)),
    -((1 / 2 : ℝ) • (G.v 0 + G.v 1)), G.o]
  have hMN : Matrix.of M * (Matrix.of fun k j => J (N j) k) = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    show ∑ k, M a k * J (N b) k = _
    rw [hJ]
    fin_cases a <;> fin_cases b <;>
      simp [M, N, ip_neg_right, ip_smul_right, ip_add_right, *] <;> norm_num
  have hdet := Matrix.det_ne_zero_of_right_inverse hMN
  have hMf : (Matrix.of M).mulVec (J f) = 0 := by
    ext a
    show ∑ k, M a k * J f k = 0
    rw [hJ]
    fin_cases a
    · exact hf 0
    · exact hf 1
    · exact hf 2
    · exact ho
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hMf
  have z0 := congrFun hz 0
  have z1 := congrFun hz 1
  have z2 := congrFun hz 2
  have z3 := congrFun hz 3
  simp [J] at z0 z1 z2 z3
  funext k
  fin_cases k <;> simp [*]

/-- **Uniqueness.** A unit vector that touches the three nodes of a gap is the child or the opposite. -/
theorem Valid.eq_child_or_opposite (h : G.Valid) {d : LVec} (hd : ip d d = 1)
    (ht : ∀ i, ip d (G.v i) = -1) : d = G.child ∨ d = G.opposite := by
  have hgram := h.gram
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4, b5, b6⟩, c1, c2, c3, c4, c5, c6⟩ := hgram
  -- `d` and `v 0 + v 1 + v 2 + ⟨d, o⟩ o` have the same products with the nodes and with `o`
  have hdc : d = G.v 0 + G.v 1 + G.v 2 + ip d G.o • G.o := by
    rw [← sub_eq_zero]
    refine h.eq_zero (fun i => ?_) ?_
    · rw [ip_comm]
      have := ht i
      fin_cases i <;> simp only [ip_sub_left, ip_add_left, ip_smul_left, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, *] at this ⊢ <;> norm_num
    · rw [ip_comm]
      simp only [ip_sub_left, ip_add_left, ip_smul_left, *]; ring
  generalize ip d G.o = c at hdc
  have hc : (c - 2) * (c + 2) = 0 := by
    rw [hdc] at hd
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, *] at hd
    linarith
  rcases mul_eq_zero.1 hc with h2 | h2
  · left
    rw [hdc, show c = 2 by linarith, child, two_smul, add_assoc]
    simp [add_assoc]
  · right
    rw [hdc, show c = -2 by linarith, opposite]
    funext k; simp; ring

end TriGap

end Malfatti
