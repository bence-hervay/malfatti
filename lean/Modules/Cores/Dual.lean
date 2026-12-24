import Modules.General.GasketTree

/-!
# The circle orthogonal to three nodes

Three nodes `a`, `b`, `d` of a packing that touch each other bound a region. The vector `orth a b d` is orthogonal to the three. It is a circle that
separates what is in the region from what is outside: a node `x` is inside iff `0 < ip x (orth a b d)`.

`Tri κ a b d o` says that `d` touches `a` and `b`, that `ip a b = κ` (`-1` if they touch, the cosine of the angle of the normals if both are sides), and that `o` is
the unit vector orthogonal to the three. This is one form for all regions that are bounded by at least one disc. Every vector is a combination of the four
(`Tri.expand`), so that all products follow from the products with the four (`Tri.ip_eq`):

* `Tri.ne_zero`: a disc that overlaps none of the three is inside or outside;
* `Tri.same_side`: two nodes that touch are both inside or both outside;
* `Tri.le_neg_one`: something inside and something outside do not overlap;
* `Tri.side_neg`: a side is outside.
-/

namespace Malfatti

open LVec

namespace Cores

/-! ### The orthogonal vector -/

/-- The vector orthogonal to `a`, `b`, `c`, up to a factor; `-4 ip (orth a b c) x` is the determinant of `a`, `b`, `c`, `x`. -/
noncomputable def orth (a b c : LVec) : LVec :=
  ![(a 1 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 1 * c 3 - b 3 * c 1) + a 3 * (b 1 * c 2 - b 2 * c 1)) / 4,
    -(a 0 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 2 - b 2 * c 0)) / 4,
    (a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)) / 2,
    -(a 0 * (b 1 * c 3 - b 3 * c 1) - a 1 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 1 - b 1 * c 0)) / 2]

lemma orth_curv (a b c : LVec) : orth a b c 2
    = (a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)) / 2 := rfl

lemma orth_cyc (a b c : LVec) : orth b c a = orth a b c := by
  funext k; fin_cases k <;> simp [orth] <;> ring

lemma orth_swap (a b c : LVec) : orth b a c = -orth a b c := by
  funext k; fin_cases k <;> simp [orth] <;> ring

lemma ip_orth_left (a b c : LVec) : ip a (orth a b c) = 0 := by simp [ip, orth]; ring
lemma ip_orth_mid (a b c : LVec) : ip b (orth a b c) = 0 := by simp [ip, orth]; ring
lemma ip_orth_right (a b c : LVec) : ip c (orth a b c) = 0 := by simp [ip, orth]; ring

/-- The sign changes if the third node and the point are exchanged. -/
lemma ip_orth_exchange (a b c d : LVec) : ip d (orth a b c) = -ip c (orth a b d) := by simp [ip, orth]; ring

/-- The length of the orthogonal vector is the determinant of the Gram matrix. -/
lemma ip_orth_self (a b c : LVec) : ip (orth a b c) (orth a b c)
    = -(ip a a * (ip b b * ip c c - ip b c ^ 2) - ip a b * (ip a b * ip c c - ip b c * ip a c)
      + ip a c * (ip a b * ip b c - ip b b * ip a c)) / 4 := by
  simp [ip, orth]; ring

/-- Five vectors in a space of dimension four are dependent; the fifth is the point at infinity. -/
lemma orth_edge (a b c d q : LVec) : q 2 * ip d (orth a b c)
    = ip d q * orth a b c 2 - ip c q * orth a b d 2 - ip a q * orth b c d 2 + ip b q * orth a c d 2 := by
  simp [ip, orth]; ring

/-! ### Vectors from their products with a basis -/

/-- If `B` and `C` are dual bases, every vector is a combination of the vectors in `B`. -/
lemma expand_of_dual {B C : Fin 4 → LVec} (h : ∀ i j, ip (B i) (C j) = if i = j then 1 else 0) (x : LVec) :
    x = ip x (C 0) • B 0 + ip x (C 1) • B 1 + ip x (C 2) • B 2 + ip x (C 3) • B 3 := by
  let J : LVec → LVec := fun w => ![w 0, w 1, -(w 3) / 2, -(w 2) / 2]
  have hJ : ∀ v w : LVec, ∑ k, v k * J w k = ip v w := fun v w => by
    simp [J, Fin.sum_univ_four, ip]; ring
  have hBC : Matrix.of B * (Matrix.of fun k j => J (C j) k) = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    show ∑ k, B a k * J (C b) k = _
    rw [hJ, h, Matrix.one_apply]
  have hCB := mul_eq_one_comm.1 hBC
  funext l
  have e : ∀ k, ∑ j, J (C j) k * B j l = if k = l then 1 else 0 := fun k => by
    have := congrFun (congrFun hCB k) l
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have hx : x l = ∑ k, x k * ∑ j, J (C j) k * B j l := by simp [e]
  rw [hx]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hJ, Fin.sum_univ_four]
  ring

/-! ### Three nodes and their orthogonal circle -/

/-- The products of three nodes `a`, `b`, `d` that bound a region, and of the circle `o` orthogonal to them. -/
structure Tri (κ : ℝ) (a b d o : LVec) : Prop where
  lower : -1 ≤ κ
  upper : κ < 1
  aa : ip a a = 1
  bb : ip b b = 1
  dd : ip d d = 1
  ab : ip a b = κ
  ad : ip a d = -1
  bd : ip b d = -1
  ao : ip a o = 0
  bo : ip b o = 0
  dO : ip d o = 0
  oo : ip o o = 1

/-- What the products with `a`, `b`, `d` add to a product of two vectors. -/
noncomputable def gramRest (κ : ℝ) (a b d x y : LVec) : ℝ :=
  (ip x b + ip x d) * ip y a + (ip x a + ip x d) * ip y b + (ip x a + ip x b + (1 + κ) * ip x d) * ip y d

/-- What all other nodes `y` satisfy: they are far enough from the three. -/
structure Far (κ : ℝ) (a b d y : LVec) : Prop where
  bd : ip y b + ip y d < 0
  ad : ip y a + ip y d < 0
  ab : ip y a + ip y b + (1 + κ) * ip y d < 0
  sum : 2 * (ip y a + ip y b) + (3 + κ) * ip y d < -(1 - κ)

/-- A disc that overlaps none of the three. -/
structure Off (a b d x : LVec) : Prop where
  fst : ip x a ≤ -1
  snd : ip x b ≤ -1
  trd : ip x d ≤ -1

lemma Off.far {κ : ℝ} {a b d x : LVec} (hκ : -1 ≤ κ) (h : Off a b d x) : Far κ a b d x := by
  obtain ⟨h1, h2, h3⟩ := h
  have : (1 + κ) * ip x d ≤ (1 + κ) * -1 := mul_le_mul_of_nonneg_left h3 (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

namespace Tri

variable {κ : ℝ} {a b d o : LVec}

/-- The dual basis. -/
noncomputable def dual (κ : ℝ) (a b d o : LVec) : Fin 4 → LVec :=
  ![(-(1 - κ)⁻¹) • (b + d), (-(1 - κ)⁻¹) • (a + d), (-(1 - κ)⁻¹) • (a + b + (1 + κ) • d), o]

lemma dual_spec (h : Tri κ a b d o) (i j : Fin 4) : ip (![a, b, d, o] i) (dual κ a b d o j) = if i = j then 1 else 0 := by
  have hk : 1 - κ ≠ 0 := by linarith [h.upper]
  have := h.aa; have := h.bb; have := h.dd; have := h.ab; have := h.ad; have := h.bd; have := h.ao; have := h.bo; have := h.dO
  have := h.oo
  have e1 : ip b a = κ := by rw [ip_comm]; exact h.ab
  have e2 : ip d a = -1 := by rw [ip_comm]; exact h.ad
  have e3 : ip d b = -1 := by rw [ip_comm]; exact h.bd
  have e4 : ip o a = 0 := by rw [ip_comm]; exact h.ao
  have e5 : ip o b = 0 := by rw [ip_comm]; exact h.bo
  have e6 : ip o d = 0 := by rw [ip_comm]; exact h.dO
  fin_cases i <;> fin_cases j <;> simp [dual, ip_smul_right, ip_add_right, ip_neg_right, *] <;>
    field_simp <;> ring

/-- **Coordinates.** A vector is known from its products with the three nodes and their circle. -/
lemma expand (h : Tri κ a b d o) (x : LVec) :
    x = (-(1 - κ)⁻¹ * (ip x b + ip x d)) • a + (-(1 - κ)⁻¹ * (ip x a + ip x d)) • b
      + (-(1 - κ)⁻¹ * (ip x a + ip x b + (1 + κ) * ip x d)) • d + ip x o • o := by
  have := expand_of_dual (B := ![a, b, d, o]) (C := dual κ a b d o) h.dual_spec x
  simpa only [dual, Matrix.cons_val, ip_smul_right, ip_add_right] using this

lemma ip_eq (h : Tri κ a b d o) (x y : LVec) : ip x y = ip x o * ip y o - (1 - κ)⁻¹ * gramRest κ a b d x y := by
  have e := congrArg (fun z => ip z y) (h.expand x)
  simp only [ip_add_left, ip_smul_left] at e
  rw [e, ip_comm a y, ip_comm b y, ip_comm d y, ip_comm o y, gramRest]
  ring

/-- If `x` is a disc and `y` is any other node, the rest is large. -/
lemma gramRest_lt (h : Tri κ a b d o) {x y : LVec} (hx : Off a b d x) (hy : Far κ a b d y) : 1 < (1 - κ)⁻¹ * gramRest κ a b d x y := by
  have hk : 0 < 1 - κ := by linarith [h.upper]
  rw [← div_eq_inv_mul, lt_div_iff₀ hk]
  have h1 := mul_nonneg (sub_nonneg.2 hx.fst) (neg_nonneg.2 hy.bd.le)
  have h2 := mul_nonneg (sub_nonneg.2 hx.snd) (neg_nonneg.2 hy.ad.le)
  have h3 := mul_nonneg (sub_nonneg.2 hx.trd) (neg_nonneg.2 hy.ab.le)
  have h4 := hy.sum
  unfold gramRest
  nlinarith

/-- **A disc that overlaps none of the three nodes is inside or outside.** -/
lemma ne_zero (h : Tri κ a b d o) {x : LVec} (h1 : ip x x = 1) (hx : Off a b d x) : ip x o ≠ 0 := fun h0 => by
  have h2 := h.ip_eq x x
  have h3 := h.gramRest_lt hx (hx.far h.lower)
  rw [h1, h0] at h2
  linarith

/-- **Two nodes that touch are both inside or both outside.** One of them has to be a disc. -/
lemma same_side (h : Tri κ a b d o) {x y : LVec} (hx : Off a b d x) (hy : Far κ a b d y) (hxy : ip x y = -1) :
    0 < ip x o * ip y o := by
  have h2 := h.ip_eq x y
  have h3 := h.gramRest_lt hx hy
  linarith

/-- **Something inside and something outside do not overlap.** -/
lemma le_neg_one (h : Tri κ a b d o) {x y : LVec} (hx : Off a b d x) (hy : Far κ a b d y) (h0 : 0 ≤ ip x o) (h1 : ip y o ≤ 0) :
    ip x y ≤ -1 := by
  have h2 := h.ip_eq x y
  have h3 := h.gramRest_lt hx hy
  have h4 := mul_nonneg h0 (neg_nonneg.2 h1)
  linarith

/-- **A side is outside**: its curvature is `0`. -/
lemma side_neg (h : Tri κ a b d o) {y : LVec} (hy : Far κ a b d y) (hy2 : y 2 = 0) (ha : 0 ≤ a 2) (hb : 0 ≤ b 2) (hd : 0 < d 2)
    (ho : 0 < o 2) : ip y o < 0 := by
  have hk : 0 < (1 - κ)⁻¹ := inv_pos.2 (by linarith [h.upper])
  have e := congrFun (h.expand y) 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy2] at e
  have h1 := mul_nonneg (mul_pos hk (neg_pos.2 hy.bd)).le ha
  have h2 := mul_nonneg (mul_pos hk (neg_pos.2 hy.ad)).le hb
  have h3 := mul_pos (mul_pos hk (neg_pos.2 hy.ab)) hd
  by_contra hc
  have h4 := mul_nonneg (not_lt.1 hc) ho.le
  linarith

/-- The vector `orth a b d` is a multiple of the unit vector `o`. -/
lemma eq_smul (h : Tri κ a b d o) {x : LVec} (h1 : ip x a = 0) (h2 : ip x b = 0) (h3 : ip x d = 0) : x = ip x o • o := by
  have e := h.expand x
  simpa [h1, h2, h3] using e

end Tri

/-- Three nodes make a `Tri` with the unit vector in the direction of `orth a b d`. -/
lemma tri_orth {κ : ℝ} {a b d : LVec} (h1 : -1 ≤ κ) (h2 : κ < 1) (aa : ip a a = 1) (bb : ip b b = 1) (dd : ip d d = 1) (ab : ip a b = κ)
    (ad : ip a d = -1) (bd : ip b d = -1) : Tri κ a b d ((2 * (1 - κ)⁻¹) • orth a b d) where
  lower := h1
  upper := h2
  aa := aa
  bb := bb
  dd := dd
  ab := ab
  ad := ad
  bd := bd
  ao := by rw [ip_smul_right, ip_orth_left, mul_zero]
  bo := by rw [ip_smul_right, ip_orth_mid, mul_zero]
  dO := by rw [ip_smul_right, ip_orth_right, mul_zero]
  oo := by
    have hk : 1 - κ ≠ 0 := by linarith
    rw [ip_smul_right, ip_smul_left, ip_orth_self, aa, bb, dd, ab, ad, bd]
    field_simp; ring

end Cores

end Malfatti
