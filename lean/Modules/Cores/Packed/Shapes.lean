import Modules.Cores.Packed.Contacts

/-!
# The numbers of a shape

`shape_digits`: the numbers in `shape K J a D` in digits. The disc with the node `v` has the coordinates `X v`, `Y v`, `R v`, `S v`, which are pieces of `D`. The conditions for the outer nodes are linear, with the
coefficients `lin K a u`.
-/

namespace Malfatti

namespace Cores

namespace Packed

open Finset

variable {m : ℕ} {f g : ℕ → ℕ}

/-! ### Reading the digits -/

/-- `w` bits of `D` for the disc `v`, from the place `t` on. -/
def piece (m D t w v : ℕ) : ℕ := if IsDisc m v then (D >>> (128 * v + t)) % 2 ^ w else 0

lemma piece_lt (m D t w v : ℕ) : piece m D t w v < 2 ^ w := by
  unfold piece; split
  · exact Nat.mod_lt _ (by positivity)
  · positivity

lemma piece_zero (D t w : ℕ) {v : ℕ} (h : ¬ IsDisc m v) : piece m D t w v = 0 := ite_eq_right h

lemma cols_piece (m D t : ℕ) {w : ℕ} (hw : w ≤ 128) : D >>> t &&& cols m (2 ^ w - 1) = col (m + 4) (piece m D t w) := by
  have h2 : (2 : ℕ) ^ w ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) hw
  have h1 : 2 ^ w - 1 < 2 ^ 128 := by have := Nat.two_pow_pos w; omega
  refine eq_of_bits (s := 128) (by norm_num) fun u j hj => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_cols m _ j h1 hj, Nat.testBit_two_pow_sub_one, col, testBit_num_add hj fun u _ => (piece_lt m D t w u).trans_le h2]
  by_cases h : IsDisc m u
  · have hu : u < m + 4 := by have := h.2; omega
    simp only [piece, h, hu, ite_eq_left, decide_true, Bool.true_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    rw [Bool.and_comm, show t + (128 * u + j) = 128 * u + t + j by ring]
  · simp [piece, h]

/-- A row of digits, as digits of 128 bits. -/
lemma testBit_row {M : ℕ} (hM : 0 < M) (hg : ∀ v < M, g v < 2 ^ 128) (i : ℕ) {j : ℕ} (hj : j < 128) :
    (row M g).testBit (128 * i + j) = (decide (i < M * M) && (if i % M = 0 then g (i / M) else 0).testBit j) := by
  have h : row M g = mat M fun u v => (if u = 0 then 1 else 0) * g v := by
    rw [← col_mul_row, col, num]
    rw [Finset.sum_eq_single 0 (fun u _ hu => by simp [hu]) (fun h => absurd (mem_range.2 hM) h)]; simp
  rw [h, mat_eq_num hM, testBit_num_add hj fun p hp => ?_]
  · congr 2; split <;> simp
  · split
    · simpa using hg _ (Nat.div_lt_of_lt_mul hp)
    · simp

lemma toRows_col {w : ℕ} (hw : w ≤ 128) (h : ∀ v, f v < 2 ^ w) (h0 : ∀ v, ¬ IsDisc m v → f v = 0) : toRows m (2 ^ w - 1) (col (m + 4) f) = row (m + 4) f := by
  have h2 : (2 : ℕ) ^ w ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) hw
  have h1 : 2 ^ w - 1 < 2 ^ 128 := by have := Nat.two_pow_pos w; omega
  have e1 : toRows m (2 ^ w - 1) (col (m + 4) f) = col (m + 4) f * rep (128 * (m + 3)) (m + 3) &&& rows m (2 ^ w - 1) := rfl
  -- the product is a matrix with `m + 3` columns, all rows are the same
  have e2 : col (m + 4) f * rep (128 * (m + 3)) (m + 3) = mat (m + 3) fun u _ => f u := by
    have : col (m + 4) f = col (m + 3) f := by
      rw [col, col, show m + 4 = m + 3 + 1 by ring, num_succ, h0 (m + 3) fun h => by have := h.2; omega]; simp
    rw [this, rep_eq (show 0 < 128 * (m + 3) by omega), ← row, col_mul_row]; simp
  have e3 : rows m (2 ^ w - 1) = row (m + 4) fun v => if IsDisc m v then 2 ^ w - 1 else 0 := by
    rw [rows_eq, mul_comm, row, mul_num, row]; exact num_congr fun v _ => by split <;> simp
  rw [e1, e2, e3]
  refine eq_of_bits (s := 128) (by norm_num) fun i j hj => ?_
  rw [Nat.testBit_and, testBit_row (by omega) (fun v _ => by split; exacts [h1, by positivity]) i hj, testBit_row (by omega) (fun v _ => (h v).trans_le h2) i hj,
    mat_eq_num (by omega), testBit_num_add hj fun p _ => (h _).trans_le h2]
  by_cases hi : i % (m + 4) = 0
  · rw [ite_eq_left hi, ite_eq_left hi]
    set v := i / (m + 4) with hv
    have hi' : i = (m + 4) * v := by have := Nat.div_add_mod i (m + 4); rw [hi, add_zero] at this; exact this.symm
    by_cases hd : IsDisc m v
    · have hv3 := hd.2
      have a1 : i % (m + 3) = v := by rw [hi', show (m + 4) * v = v + (m + 3) * v by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv3]
      have a2 : i < (m + 3) * (m + 3) := by
        rw [hi']
        obtain ⟨c, hc⟩ : ∃ c, m + 3 = v + 1 + c := ⟨m + 3 - (v + 1), by omega⟩
        rw [show m + 4 = m + 3 + 1 by ring, hc]; nlinarith
      have a3 : i < (m + 4) * (m + 4) := a2.trans (by nlinarith)
      rw [a1, ite_eq_left hd, Nat.testBit_two_pow_sub_one, decide_eq_true a2, decide_eq_true a3]
      by_cases hjw : j < w
      · simp [hjw]
      · have : (f v).testBit j = false := Nat.testBit_lt_two_pow ((h v).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [this]
    · rw [ite_eq_right hd, h0 v hd]; simp
  · rw [ite_eq_right hi, ite_eq_right hi]; simp

/-! ### The coefficients -/

/-- Three digits. -/
def dig3 (a b c u : ℕ) : ℕ := if u = 0 then a else if u = 1 then b else if u = 2 then c else 0

lemma pack3_col (a b c m : ℕ) : pack3 a b c = col (m + 4) (dig3 a b c) := by
  have h : pack3 a b c = a + 2 ^ 128 * (b + 2 ^ 128 * c) := by
    simp only [pack3, Nat.add_eq, Nat.mul_eq]; norm_num [base]
  rw [h, col, num, show m + 4 = 3 + (m + 1) by ring, sum_range_add]
  have : ∑ x ∈ range (m + 1), dig3 a b c (3 + x) * 2 ^ (128 * (3 + x)) = 0 := sum_eq_zero fun x _ => by simp [dig3, show 3 + x ≠ 1 by omega, show 3 + x ≠ 2 by omega]
  rw [this, sum_range_succ, sum_range_succ, sum_range_succ]
  simp only [dig3, sum_range_zero]
  norm_num
  ring

lemma nodes_col (a m : ℕ) : nodes a = col (m + 4) fun u => if u < 3 then a else 0 := by
  have h : nodes a = pack3 a a a := by simp only [nodes, pack3, Nat.add_eq, Nat.mul_eq]; norm_num [base]; ring
  rw [h, pack3_col a a a m]
  refine num_congr fun u _ => ?_
  simp only [dig3]
  split_ifs <;> first | rfl | omega

/-- The coefficients of a linear function of the coordinates of a disc. -/
structure Lin where
  x : ℤ
  y : ℤ
  r : ℤ
  s : ℤ
  o : ℤ

/-- The condition for the outer node `u` at the shape `a`: this function is not negative. -/
def lin (K : Kind) (a : Param) (u : ℕ) : Lin :=
  match K, u with
  | .triangle, 0 => ⟨0, -1, 1, 0, 2 ^ 22⟩
  | .corner, 0 => ⟨2 ^ 27 * a.p ^ 2, 2 ^ 23 * a.p ^ 2 - 2 ^ 53, 2 ^ 53, -a.p ^ 2, 2 ^ 75 - (2 ^ 52 + 2 ^ 44) * a.p ^ 2⟩
  | .gap, 0 => ⟨2 ^ 43 * a.p, 2 ^ 39 * a.p - 2 ^ 53, 2 ^ 53, -(2 ^ 16 * a.p), 2 ^ 75 - (2 ^ 52 + 2 ^ 44) * (2 ^ 16 * a.p)⟩
  | .gap, 1 => ⟨2 ^ 27, 5 * 2 ^ 21, 2 ^ 21, -1, -(2 ^ 52 + 24 * 2 ^ 40)⟩
  | .gap, _ => ⟨2 ^ 27 * (a.q ^ 2 - 2 ^ 16 * a.p) - 2 ^ 38 * a.q, 2 ^ 23 * (a.q ^ 2 - 2 ^ 16 * a.p) - 2 ^ 37 * a.p + 2 ^ 53, 2 ^ 37 * a.p + 2 ^ 53, -(a.q ^ 2 - 2 ^ 16 * a.p),
      2 ^ 59 * a.p + 2 ^ 64 * a.q - 3 * 2 ^ 74 - (2 ^ 52 + 2 ^ 44) * (a.q ^ 2 - 2 ^ 16 * a.p)⟩
  | _, 1 => ⟨2 ^ 17 * a.q, 2 ^ 32 - a.q ^ 2, 2 ^ 32 + a.q ^ 2, 0, 2 ^ 22 * a.q ^ 2 - 2 ^ 43 * a.q - 3 * 2 ^ 53⟩
  | _, _ => ⟨-(2 ^ 17 * a.p), 2 ^ 32 - a.p ^ 2, 2 ^ 32 + a.p ^ 2, 0, 2 ^ 22 * a.p ^ 2 + 2 ^ 43 * a.p - 3 * 2 ^ 53⟩

/-- The digits of the coefficients. -/
structure CoefDigits (m : ℕ) (c : Coef) (l : ℕ → Lin) (x y r s o : ℕ → ℕ) : Prop where
  hx : c.x = col (m + 4) x
  hy : c.y = col (m + 4) y
  hr : c.r = col (m + 4) r
  hs : c.s = col (m + 4) s
  ho : c.o = col (m + 4) o
  zero : ∀ u, 3 ≤ u → x u = 0 ∧ y u = 0 ∧ r u = 0 ∧ s u = 0 ∧ o u = 0
  eq : ∀ u < 3, (x u : ℤ) = 2 ^ 64 + (l u).x ∧ (y u : ℤ) = 2 ^ 64 + (l u).y ∧ (r u : ℤ) = 2 ^ 64 + (l u).r ∧ (s u : ℤ) = 2 ^ 40 + (l u).s ∧ (o u : ℤ) = 2 ^ 90 + (l u).o
  lt : ∀ u, x u < 2 ^ 66 ∧ y u < 2 ^ 66 ∧ r u < 2 ^ 66 ∧ s u < 2 ^ 42 ∧ o u < 2 ^ 92

lemma dig3_zero (a b c : ℕ) {u : ℕ} (h : 3 ≤ u) : dig3 a b c u = 0 := by
  simp [dig3, show u ≠ 0 by omega, show u ≠ 1 by omega, show u ≠ 2 by omega]

/-- Digits from three numbers. -/
lemma coefDigits_of (m : ℕ) {x₀ x₁ x₂ y₀ y₁ y₂ r₀ r₁ r₂ s₀ s₁ s₂ o₀ o₁ o₂ : ℕ} {c : Coef} {l : ℕ → Lin} (hc : c = ⟨pack3 x₀ x₁ x₂, pack3 y₀ y₁ y₂, pack3 r₀ r₁ r₂, pack3 s₀ s₁ s₂, pack3 o₀ o₁ o₂⟩)
    (e0 : (x₀ : ℤ) = 2 ^ 64 + (l 0).x ∧ (y₀ : ℤ) = 2 ^ 64 + (l 0).y ∧ (r₀ : ℤ) = 2 ^ 64 + (l 0).r ∧ (s₀ : ℤ) = 2 ^ 40 + (l 0).s ∧ (o₀ : ℤ) = 2 ^ 90 + (l 0).o)
    (e1 : (x₁ : ℤ) = 2 ^ 64 + (l 1).x ∧ (y₁ : ℤ) = 2 ^ 64 + (l 1).y ∧ (r₁ : ℤ) = 2 ^ 64 + (l 1).r ∧ (s₁ : ℤ) = 2 ^ 40 + (l 1).s ∧ (o₁ : ℤ) = 2 ^ 90 + (l 1).o)
    (e2 : (x₂ : ℤ) = 2 ^ 64 + (l 2).x ∧ (y₂ : ℤ) = 2 ^ 64 + (l 2).y ∧ (r₂ : ℤ) = 2 ^ 64 + (l 2).r ∧ (s₂ : ℤ) = 2 ^ 40 + (l 2).s ∧ (o₂ : ℤ) = 2 ^ 90 + (l 2).o)
    (l0 : x₀ < 2 ^ 66 ∧ y₀ < 2 ^ 66 ∧ r₀ < 2 ^ 66 ∧ s₀ < 2 ^ 42 ∧ o₀ < 2 ^ 92) (l1 : x₁ < 2 ^ 66 ∧ y₁ < 2 ^ 66 ∧ r₁ < 2 ^ 66 ∧ s₁ < 2 ^ 42 ∧ o₁ < 2 ^ 92)
    (l2 : x₂ < 2 ^ 66 ∧ y₂ < 2 ^ 66 ∧ r₂ < 2 ^ 66 ∧ s₂ < 2 ^ 42 ∧ o₂ < 2 ^ 92) : ∃ x y r s o, CoefDigits m c l x y r s o := by
  refine ⟨dig3 x₀ x₁ x₂, dig3 y₀ y₁ y₂, dig3 r₀ r₁ r₂, dig3 s₀ s₁ s₂, dig3 o₀ o₁ o₂, by rw [hc]; exact pack3_col _ _ _ m, by rw [hc]; exact pack3_col _ _ _ m, by rw [hc]; exact pack3_col _ _ _ m,
    by rw [hc]; exact pack3_col _ _ _ m, by rw [hc]; exact pack3_col _ _ _ m, fun u hu => ?_, fun u hu => ?_, fun u => ?_⟩
  · simp only [dig3_zero _ _ _ hu, and_self]
  · interval_cases u
    exacts [e0, e1, e2]
  · by_cases hu : u < 3
    · interval_cases u
      exacts [l0, l1, l2]
    · simp only [dig3_zero _ _ _ (not_lt.1 hu)]; norm_num

lemma coefT_eq (a : Param) : coefT a = ⟨pack3 (2 ^ 64) (2 ^ 64 + 2 ^ 17 * a.q) (2 ^ 64 - 2 ^ 17 * a.p), pack3 (2 ^ 64 - 1) (2 ^ 64 + 2 ^ 32 - a.q * a.q) (2 ^ 64 + 2 ^ 32 - a.p * a.p),
    pack3 (2 ^ 64 + 1) (2 ^ 64 + 2 ^ 32 + a.q * a.q) (2 ^ 64 + 2 ^ 32 + a.p * a.p), pack3 (2 ^ 40) (2 ^ 40) (2 ^ 40),
    pack3 (2 ^ 90 + 2 ^ 22) (2 ^ 90 - 3 * 2 ^ 53 + 2 ^ 22 * (a.q * a.q) - 2 ^ 43 * a.q) (2 ^ 90 - 3 * 2 ^ 53 + 2 ^ 22 * (a.p * a.p) + 2 ^ 43 * a.p)⟩ := rfl

lemma coefC_eq (a : Param) : coefC a = ⟨pack3 (2 ^ 64 + 2 ^ 27 * (a.p * a.p)) (2 ^ 64 + 2 ^ 17 * a.q) (2 ^ 64 - 2 ^ 17 * a.p),
    pack3 (2 ^ 64 - 2 ^ 53 + 2 ^ 23 * (a.p * a.p)) (2 ^ 64 + 2 ^ 32 - a.q * a.q) (2 ^ 64 + 2 ^ 32 - a.p * a.p), pack3 (2 ^ 64 + 2 ^ 53) (2 ^ 64 + 2 ^ 32 + a.q * a.q) (2 ^ 64 + 2 ^ 32 + a.p * a.p),
    pack3 (2 ^ 40 - a.p * a.p) (2 ^ 40) (2 ^ 40),
    pack3 (2 ^ 90 + 2 ^ 75 - (2 ^ 52 + 2 ^ 44) * (a.p * a.p)) (2 ^ 90 - 3 * 2 ^ 53 + 2 ^ 22 * (a.q * a.q) - 2 ^ 43 * a.q) (2 ^ 90 - 3 * 2 ^ 53 + 2 ^ 22 * (a.p * a.p) + 2 ^ 43 * a.p)⟩ := rfl

lemma coefG_eq (a : Param) : coefG a = ⟨pack3 (2 ^ 64 + 2 ^ 27 * (2 ^ 16 * a.p)) (2 ^ 64 + 2 ^ 27) (2 ^ 64 + 2 ^ 27 * (a.q * a.q) - (2 ^ 27 * (2 ^ 16 * a.p) + 2 ^ 38 * a.q)),
    pack3 (2 ^ 64 - 2 ^ 53 + 2 ^ 23 * (2 ^ 16 * a.p)) (2 ^ 64 + 5 * 2 ^ 21) (2 ^ 64 + 2 ^ 53 + 2 ^ 23 * (a.q * a.q) - 5 * 2 ^ 21 * (2 ^ 16 * a.p)),
    pack3 (2 ^ 64 + 2 ^ 53) (2 ^ 64 + 2 ^ 21) (2 ^ 64 + 2 ^ 53 + 2 ^ 21 * (2 ^ 16 * a.p)),
    pack3 (2 ^ 40 - 2 ^ 16 * a.p) (2 ^ 40 - 1) (2 ^ 40 + 2 ^ 16 * a.p - a.q * a.q),
    pack3 (2 ^ 90 + 2 ^ 75 - (2 ^ 52 + 2 ^ 44) * (2 ^ 16 * a.p)) (2 ^ 90 - (2 ^ 52 + 24 * 2 ^ 40))
      (2 ^ 90 - 3 * 2 ^ 74 + (2 ^ 52 + 2 ^ 44 + 2 ^ 43) * (2 ^ 16 * a.p) + 2 ^ 64 * a.q - (2 ^ 52 + 2 ^ 44) * (a.q * a.q))⟩ := rfl

/-- The coefficients of `coef` are those of `lin`. -/
lemma coef_digits (m : ℕ) (K : Kind) {a : Param} (hp : a.p ≤ 2 ^ 17) (hq : a.q ≤ 2 ^ 17) : ∃ x y r s o, CoefDigits m (coef K a) (lin K a) x y r s o := by
  have hP : a.p * a.p ≤ 2 ^ 34 := by calc _ ≤ 2 ^ 17 * 2 ^ 17 := Nat.mul_le_mul hp hp
    _ = _ := by norm_num
  have hQ : a.q * a.q ≤ 2 ^ 34 := by calc _ ≤ 2 ^ 17 * 2 ^ 17 := Nat.mul_le_mul hq hq
    _ = _ := by norm_num
  obtain ⟨p, q⟩ := a
  simp only at hp hq hP hQ
  have hP' : (p : ℤ) ^ 2 = (p * p : ℕ) := by push_cast; ring
  have hQ' : (q : ℤ) ^ 2 = (q * q : ℕ) := by push_cast; ring
  cases K
  · refine coefDigits_of m (coefT_eq _) ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [lin, hP', hQ']) <;> generalize p * p = P at * <;> generalize q * q = Q at * <;> omega
  · refine coefDigits_of m (coefC_eq _) ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [lin, hP', hQ']) <;> generalize p * p = P at * <;> generalize q * q = Q at * <;> omega
  · refine coefDigits_of m (coefG_eq _) ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [lin, hQ']) <;> generalize p * p = P at * <;> generalize q * q = Q at * <;> omega

/-! ### All numbers of a shape -/

/-- The coordinates of the discs, by nodes. -/
def X (m D : ℕ) : ℕ → ℕ := piece m D 0 27
def Y (m D : ℕ) : ℕ → ℕ := piece m D 27 25
def R (m D : ℕ) : ℕ → ℕ := piece m D 52 22
def S (m D : ℕ) : ℕ → ℕ := piece m D 74 54

/-- What is added to an entry by the numbers that are added to the coefficients. -/
def plus (m D v : ℕ) : ℕ := 2 ^ 64 * (X m D v + Y m D v + R m D v) + 2 ^ 40 * S m D v + if IsDisc m v then 2 ^ 90 else 0

/-- The radius of the disc `v`, if it is in contact with the outer node `u`. -/
def radiusAt (m D c u v : ℕ) : ℕ := if c.testBit (place m u v) then R m D v else 0

/-- The numbers of a shape in digits. -/
structure ShapeDigits (K : Kind) (J : Job) (a : Param) (D : ℕ) (d : Shape) : Prop where
  c : d.c = coef K a
  x : d.x = col (J.m + 4) (X J.m D)
  y : d.y = col (J.m + 4) (Y J.m D)
  r : d.r = col (J.m + 4) (R J.m D)
  s : d.s = col (J.m + 4) (S J.m D)
  x' : d.x' = row (J.m + 4) (X J.m D)
  y' : d.y' = row (J.m + 4) (Y J.m D)
  r' : d.r' = row (J.m + 4) (R J.m D)
  s' : d.s' = row (J.m + 4) (S J.m D)
  base : d.base = mat (J.m + 4) fun u v => if u < 3 then plus J.m D v else 0
  dots : d.dots = mat (J.m + 4) fun u v => X J.m D u * X J.m D v + Y J.m D u * Y J.m D v
  rads : d.rads = mat (J.m + 4) fun u v => R J.m D u * R J.m D v
  area : d.area = ∑ v ∈ range (J.k + 3), R J.m D v * R J.m D v
  sums : d.sums = col (J.m + 4) fun u => if u < 3 then ∑ v ∈ range (J.m + 4), radiusAt J.m D J.core u v else 0

lemma nodes_row (m : ℕ) (f : ℕ → ℕ) : nodes (row (m + 4) f) = mat (m + 4) fun u v => if u < 3 then f v else 0 := by
  have h : nodes (row (m + 4) f) = nodes 1 * row (m + 4) f := by simp only [nodes, Nat.mul_eq, mul_one]
  rw [h, nodes_col 1 m, col_mul_row]
  exact mat_congr fun u _ v _ => by split <;> simp

/-- The sum of the digits on the diagonal. -/
lemma total_diag {M n : ℕ} (hM : 0 < M) (hn : n ≤ M) {F : ℕ → ℕ → ℕ} (hF : ∀ u < M, ∀ v < M, F u v < 2 ^ 128) (h : ∑ v ∈ range n, F v v < 2 ^ (128 * (M + 1)) - 1) :
    total (128 * (M + 1)) (mat M F &&& mat M fun u v => if u = v ∧ v < n then 2 ^ 128 - 1 else 0) = ∑ v ∈ range n, F v v := by
  rw [mat_land hM hF fun u _ v _ => by split <;> norm_num, ← total_num h]
  congr 1
  rw [mat, num, ← Finset.sum_subset (range_subset_range.2 hn) fun v _ hv => ?_]
  · refine sum_congr rfl fun v hv => ?_
    have hv := mem_range.1 hv
    have hv' : v < M := by omega
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (fun h => absurd (mem_range.2 hv') h), ite_eq_left ⟨rfl, hv⟩, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hF v hv' v hv')]
    congr 2; ring
  · have hv : ¬ v < n := fun h => hv (mem_range.2 h)
    exact Finset.sum_eq_zero fun u _ => by simp [hv]

lemma diag_eq (m k : ℕ) (hk : k ≤ m) (a : ℕ) : diag m k a = mat (m + 4) fun u v => if u = v ∧ IsDisc k v then a else 0 := by
  have h1 : diag m k a = rep (128 * (m + 5)) k * 2 ^ (384 * (m + 5)) * a := by simp only [diag, Nat.mul_eq, Nat.pow_eq, Nat.add_eq]
  have h2 := num_window (128 * (m + 5)) 3 k
  rw [show 128 * (m + 5) * 3 = 384 * (m + 5) by ring] at h2
  rw [h1, rep_eq (show 0 < 128 * (m + 5) by omega), ← rep', ← h2, mul_comm, mul_num, num, mat]
  rw [← Finset.sum_subset (range_subset_range.2 (show 3 + k + 1 ≤ m + 4 by omega)) fun v _ hv => ?_]
  · refine sum_congr rfl fun v hv => ?_
    have hv := mem_range.1 hv
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (fun h => absurd (mem_range.2 (by omega)) h), show 128 * (v + (m + 4) * v) = 128 * (m + 5) * v by ring]
    simp only [IsDisc, true_and, add_comm k 3]
    split <;> simp
  · have hv : ¬ v < 3 + k + 1 := fun h => hv (mem_range.2 h)
    exact Finset.sum_eq_zero fun u _ => by rw [ite_eq_right (fun h => by have := h.2.2; omega), zero_mul]

/-- The sums of the rows, if only the first three columns have digits. -/
lemma total_rows {M : ℕ} (hM : 4 ≤ M) {F : ℕ → ℕ → ℕ} (h0 : ∀ u v, 3 ≤ u → F u v = 0) (h : ∀ u, ∑ v ∈ range M, F u v < 2 ^ 128) :
    total (128 * M) (mat M F) = col M fun u => ∑ v ∈ range M, F u v := by
  have e1 : mat M F = num (128 * M) (fun v => ∑ u ∈ range M, F u v * 2 ^ (128 * u)) M := by
    rw [mat, num]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun u _ => by rw [show 128 * (u + M * v) = 128 * u + 128 * M * v by ring, pow_add, ← mul_assoc]
  have e2 : ∑ v ∈ range M, ∑ u ∈ range M, F u v * 2 ^ (128 * u) = col M fun u => ∑ v ∈ range M, F u v := by
    rw [sum_comm, col, num]; exact sum_congr rfl fun u _ => by rw [sum_mul]
  have e3 : (col M fun u => ∑ v ∈ range M, F u v) = num 128 (fun u => ∑ v ∈ range M, F u v) 3 := by
    rw [col, num, num, ← Finset.sum_subset (range_subset_range.2 (show 3 ≤ M by omega)) fun u _ hu => ?_]
    have hu : ¬ u < 3 := fun h => hu (mem_range.2 h)
    rw [sum_eq_zero fun v _ => h0 u v (by omega), zero_mul]
  rw [e1, total_num, e2]
  rw [e2, e3]
  have h1 := num_lt (s := 128) (n := 3) fun u _ => h u
  have h2 : 2 ^ (128 * 3 + 1) ≤ 2 ^ (128 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h2
  have h3 : 1 ≤ 2 ^ (128 * 3) := Nat.one_le_two_pow
  generalize 2 ^ (128 * 3) = A at *
  omega

/-- The bits for the contacts with outer nodes. -/
lemma outer_eq (m c : ℕ) : outer m c = mat (m + 4) fun u v => if u < 3 ∧ IsDisc m v ∧ c.testBit (place m u v) = true then 2 ^ 127 else 0 := by
  have h1 : rows m (nodes top) = mat (m + 4) fun u v => if IsDisc m v then (if u < 3 then 2 ^ 127 else 0) else 0 := by rw [nodes_col top m, rows_col]; rfl
  have h2 : outer m c = c &&& rows m (nodes top) := rfl
  rw [h2, h1, mat_eq_num (by omega), mat_eq_num (by omega), land_num (by norm_num) c fun p _ => by split <;> [split; skip] <;> norm_num]
  refine num_congr fun p _ => ?_
  have h3 : ∀ a : ℕ, (c >>> (128 * p)) &&& (if a = 0 then 2 ^ 127 else 0) = if a = 0 ∧ c.testBit (128 * p + 127) = true then 2 ^ 127 else 0 := fun a => by
    by_cases ha : a = 0
    · simp only [ha, ite_true, true_and]
      rw [Nat.and_two_pow, Nat.testBit_shiftRight]
      by_cases hc : c.testBit (128 * p + 127) = true <;> simp [hc]
    · simp [ha]
  have hp : place m (p % (m + 4)) (p / (m + 4)) = 128 * p + 127 := by rw [place, Nat.mod_add_div]
  rw [hp]
  by_cases a1 : IsDisc m (p / (m + 4)) <;> by_cases a2 : p % (m + 4) < 3
  · have := h3 0; simp only [ite_true, true_and] at this; simp only [a1, a2, ite_true, true_and, this]
  all_goals simp [a1, a2]

/-- The same as numbers `1`. -/
lemma outer_one (m c : ℕ) : outer m c >>> 127 = mat (m + 4) fun u v => if u < 3 ∧ IsDisc m v ∧ c.testBit (place m u v) = true then 1 else 0 := by
  have : outer m c = 2 ^ 127 * mat (m + 4) fun u v => if u < 3 ∧ IsDisc m v ∧ c.testBit (place m u v) = true then 1 else 0 := by
    rw [outer_eq, mul_mat]; exact mat_congr fun u _ v _ => by split <;> simp
  rw [this, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]

lemma X_lt (m D v : ℕ) : X m D v < 2 ^ 27 := piece_lt _ _ _ _ _
lemma Y_lt (m D v : ℕ) : Y m D v < 2 ^ 25 := piece_lt _ _ _ _ _
lemma R_lt (m D v : ℕ) : R m D v < 2 ^ 22 := piece_lt _ _ _ _ _
lemma S_lt (m D v : ℕ) : S m D v < 2 ^ 54 := piece_lt _ _ _ _ _

lemma sum_lt_of {n b c : ℕ} {f : ℕ → ℕ} (h : ∀ i, f i ≤ b) (hc : n * b < c) : ∑ i ∈ range n, f i < c := by
  refine lt_of_le_of_lt (sum_le_card_nsmul _ _ b fun i _ => h i) ?_
  simpa using hc

lemma added_eq (m x y r s : ℕ) : added m x y r s = nodes (2 ^ 64 * (x + y + r) + 2 ^ 40 * s + rows m (2 ^ 90)) := rfl

lemma added_col (m D : ℕ) : added m (row (m + 4) (X m D)) (row (m + 4) (Y m D)) (row (m + 4) (R m D)) (row (m + 4) (S m D)) = mat (m + 4) fun u v => if u < 3 then plus m D v else 0 := by
  rw [added_eq, rows_eq, mul_comm _ (2 ^ 90), row, row, row, row, row, num_add, num_add, mul_num, mul_num, mul_num, num_add, num_add, ← row, nodes_row]
  refine mat_congr fun u _ v _ => ?_
  split
  · simp only [plus]; split <;> simp
  · rfl

lemma shape_base (K : Kind) (J : Job) (a : Param) (D : ℕ) :
    (shape K J a D).base = added J.m (shape K J a D).x' (shape K J a D).y' (shape K J a D).r' (shape K J a D).s' := by simp only [shape]

/-- **The numbers of a shape.** -/
theorem shape_digits (K : Kind) (J : Job) (a : Param) (D : ℕ) (hk : J.k ≤ J.m) (hm : J.m ≤ 1024) : ShapeDigits K J a D (shape K J a D) := by
  obtain ⟨k, m, core, all, often, once⟩ := J
  simp only at hk hm
  have hx : D &&& cols m (2 ^ 27 - 1) = col (m + 4) (X m D) := by have := cols_piece m D 0 (w := 27) (by norm_num); rwa [Nat.shiftRight_zero] at this
  have hy : D >>> 27 &&& cols m (2 ^ 25 - 1) = col (m + 4) (Y m D) := cols_piece m D 27 (by norm_num)
  have hr : D >>> 52 &&& cols m (2 ^ 22 - 1) = col (m + 4) (R m D) := cols_piece m D 52 (by norm_num)
  have hs : D >>> 74 &&& cols m (2 ^ 54 - 1) = col (m + 4) (S m D) := cols_piece m D 74 (by norm_num)
  have hx' : toRows m (2 ^ 27 - 1) (col (m + 4) (X m D)) = row (m + 4) (X m D) := toRows_col (by norm_num) (X_lt m D) fun v => piece_zero _ _ _
  have hy' : toRows m (2 ^ 25 - 1) (col (m + 4) (Y m D)) = row (m + 4) (Y m D) := toRows_col (by norm_num) (Y_lt m D) fun v => piece_zero _ _ _
  have hr' : toRows m (2 ^ 22 - 1) (col (m + 4) (R m D)) = row (m + 4) (R m D) := toRows_col (by norm_num) (R_lt m D) fun v => piece_zero _ _ _
  have hs' : toRows m (2 ^ 54 - 1) (col (m + 4) (S m D)) = row (m + 4) (S m D) := toRows_col (by norm_num) (S_lt m D) fun v => piece_zero _ _ _
  have hR : col (m + 4) (R m D) * row (m + 4) (R m D) = mat (m + 4) fun u v => R m D u * R m D v := col_mul_row _ _ _
  have hRR : ∀ u v, R m D u * R m D v ≤ 2 ^ 44 := fun u v => by
    calc _ ≤ 2 ^ 22 * 2 ^ 22 := Nat.mul_le_mul (R_lt m D u).le (R_lt m D v).le
      _ = _ := by norm_num
  set d := shape K ⟨k, m, core, all, often, once⟩ a D with hd
  have ex : d.x = col (m + 4) (X m D) := hx
  have ey : d.y = col (m + 4) (Y m D) := hy
  have er : d.r = col (m + 4) (R m D) := hr
  have es : d.s = col (m + 4) (S m D) := hs
  have ex' : d.x' = row (m + 4) (X m D) := by rw [← hx', ← ex]; rfl
  have ey' : d.y' = row (m + 4) (Y m D) := by rw [← hy', ← ey]; rfl
  have er' : d.r' = row (m + 4) (R m D) := by rw [← hr', ← er]; rfl
  have es' : d.s' = row (m + 4) (S m D) := by rw [← hs', ← es]; rfl
  have eR : d.rads = mat (m + 4) fun u v => R m D u * R m D v := by
    have e : d.rads = Nat.mul d.r d.r' := rfl
    rw [e, er, er', Nat.mul_eq, hR]
  refine ⟨rfl, ex, ey, er, es, ex', ey', er', es', ?_, ?_, eR, ?_, ?_⟩
  · have e : d.base = added m d.x' d.y' d.r' d.s' := shape_base _ _ _ _
    rw [e, ex', ey', er', es', added_col]
  · have e : d.dots = Nat.add (Nat.mul d.x d.x') (Nat.mul d.y d.y') := rfl
    rw [e, ex, ey, ex', ey', Nat.add_eq, Nat.mul_eq, Nat.mul_eq, col_mul_row, col_mul_row, mat_add]
  · have e : d.area = total (128 * (m + 4 + 1)) (d.rads &&& diag m k (2 ^ 128 - 1)) := rfl
    have hF : ∀ u < m + 4, ∀ v < m + 4, R m D u * R m D v < 2 ^ 128 := fun u _ v _ => (hRR u v).trans_lt (by norm_num)
    rw [e, eR, diag_eq m k hk, ← total_diag (n := k + 3) (F := fun u v => R m D u * R m D v) (by omega) (by omega) hF]
    · congr 1
      rw [mat_land (by omega) hF fun u _ v _ => by split <;> norm_num, mat_land (by omega) hF fun u _ v _ => by split <;> norm_num]
      refine mat_congr fun u _ v _ => ?_
      by_cases hv : 3 ≤ v
      · simp only [IsDisc, hv, true_and]
      · have : R m D v = 0 := piece_zero _ _ _ fun h => hv h.1
        simp [this]
    · refine sum_lt_of (b := 2 ^ 44) (fun v => hRR v v) ?_
      have h1 : (k + 3) * 2 ^ 44 ≤ 1027 * 2 ^ 44 := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ 128 ≤ 2 ^ (128 * (m + 4 + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      generalize 2 ^ (128 * (m + 4 + 1)) = A at *
      omega
  · have e : d.sums = total (128 * (m + 4)) (nodes d.r' &&& (outer m core >>> 127) * (2 ^ 128 - 1)) := rfl
    rw [e, er', nodes_row, outer_one, mul_comm (mat _ _) (2 ^ 128 - 1), mul_mat, mat_land (by omega) (fun u _ v _ => by split; exacts [(R_lt m D v).trans (by norm_num), by norm_num]) fun u _ v _ => by split <;> norm_num]
    have h1 : (mat (m + 4) fun u v => (if u < 3 then R m D v else 0) &&& (2 ^ 128 - 1) * if u < 3 ∧ IsDisc m v ∧ core.testBit (place m u v) = true then 1 else 0)
        = mat (m + 4) fun u v => if u < 3 then radiusAt m D core u v else 0 := mat_congr fun u _ v _ => by
      by_cases hu : u < 3
      · by_cases hv : IsDisc m v
        · by_cases hc : core.testBit (place m u v) = true
          · simp only [hu, hv, hc, radiusAt, ite_true, and_self, mul_one]
            rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ((R_lt m D v).trans (by norm_num))]
          · simp [hc, radiusAt]
        · have : R m D v = 0 := piece_zero _ _ _ hv
          simp [this, radiusAt]
      · simp [hu]
    rw [h1, total_rows (by omega)]
    · exact num_congr fun u _ => by split <;> simp
    · intro u v hu; exact ite_eq_right (by omega)
    · intro u
      refine sum_lt_of (b := 2 ^ 22) (fun v => ?_) ?_
      · split
        · unfold radiusAt; split
          exacts [(R_lt m D v).le, by norm_num]
        · norm_num
      · calc (m + 4) * 2 ^ 22 ≤ 1028 * 2 ^ 22 := Nat.mul_le_mul_right _ (by omega)
          _ < _ := by norm_num

end Packed

end Cores

end Malfatti
