import Modules.Cores.Packed.Shapes

/-!
# What the tests say

`ok_sound`: the checks for one shape, `pairOK_sound` and `apart_sound`: the tests for two corners of a cell, all as inequalities between integers.
-/

namespace Malfatti

namespace Cores

namespace Packed

open Finset

/-- The value of a linear function at the disc `v`. -/
def Lin.at (l : Lin) (m D v : ℕ) : ℤ := l.x * X m D v + l.y * Y m D v + l.r * R m D v + l.s * S m D v + l.o

variable {m : ℕ} {K : Kind} {J : Job} {a b : Param} {D E : ℕ} {d e : Shape}

/-! ### The matrix for one set of coefficients and one set of discs -/

/-- The entries of `half`. -/
def halfAt (x y r s : ℕ → ℕ) (m D u v : ℕ) : ℕ := x u * X m D v + y u * Y m D v + r u * R m D v + s u * S m D v

lemma half_eq {c : Coef} {l : ℕ → Lin} {x y r s o : ℕ → ℕ} (hc : CoefDigits J.m c l x y r s o) (hd : ShapeDigits K J a D d) : half c d = mat (J.m + 4) (halfAt x y r s J.m D) := by
  have h : half c d = Nat.add (Nat.add (Nat.add (Nat.mul c.x d.x') (Nat.mul c.y d.y')) (Nat.mul c.r d.r')) (Nat.mul c.s d.s') := rfl
  rw [h, hc.hx, hc.hy, hc.hr, hc.hs, hd.x', hd.y', hd.r', hd.s']
  simp only [Nat.add_eq, Nat.mul_eq, col_mul_row, mat_add]
  rfl

lemma halfAt_lt {c : Coef} {l : ℕ → Lin} {x y r s o : ℕ → ℕ} (hc : CoefDigits m c l x y r s o) (D u v : ℕ) : halfAt x y r s m D u v < 2 ^ 100 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hc.lt u
  have a1 := Nat.mul_le_mul h1.le (X_lt m D v).le
  have a2 := Nat.mul_le_mul h2.le (Y_lt m D v).le
  have a3 := Nat.mul_le_mul h3.le (R_lt m D v).le
  have a4 := Nat.mul_le_mul h4.le (S_lt m D v).le
  unfold halfAt
  norm_num at *
  omega

lemma halfAt_zero {c : Coef} {l : ℕ → Lin} {x y r s o : ℕ → ℕ} (hc : CoefDigits m c l x y r s o) (D : ℕ) {u : ℕ} (hu : 3 ≤ u) (v : ℕ) : halfAt x y r s m D u v = 0 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hc.zero u hu
  simp [halfAt, h1, h2, h3, h4]

lemma plus_lt (m D v : ℕ) : plus m D v < 2 ^ 100 := by
  have h1 := X_lt m D v
  have h2 := Y_lt m D v
  have h3 := R_lt m D v
  have h4 := S_lt m D v
  unfold plus
  split <;> omega

/-- The entries without the numbers that were added to the coefficients. -/
lemma halfAt_cast {c : Coef} {l : ℕ → Lin} {x y r s o : ℕ → ℕ} (hc : CoefDigits m c l x y r s o) (D : ℕ) {u v : ℕ} (hu : u < 3) (hv : IsDisc m v) :
    ((halfAt x y r s m D u v + o u : ℕ) : ℤ) = (l u).at m D v + plus m D v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc.eq u hu
  simp only [halfAt, plus, hv, ite_true, Lin.at]
  push_cast
  rw [h1, h2, h3, h4, h5]; ring

lemma rows_o {c : Coef} {l : ℕ → Lin} {x y r s o : ℕ → ℕ} (hc : CoefDigits m c l x y r s o) : rows m c.o = mat (m + 4) fun u v => if IsDisc m v then o u else 0 := by rw [hc.ho, rows_col]

/-! ### One shape -/

/-- What `ok` says. The nodes of the discs are `3, …, m + 2`. -/
structure ShapeOK (K : Kind) (J : Job) (low : ℕ) (a : Param) (D : ℕ) : Prop where
  p : a.p ≤ 2 ^ 17
  q : a.q ≤ 2 ^ 17
  sq : ∀ v, X J.m D v * X J.m D v + Y J.m D v * Y J.m D v = S J.m D v + R J.m D v * R J.m D v
  low : ∀ v, IsDisc J.m v → R J.m D v + 2 ^ 22 ≤ Y J.m D v + low
  node : ∀ u < 3, ∀ v, IsDisc J.m v → J.all.testBit (place J.m u v) = true → 0 ≤ (lin K a u).at J.m D v
  pair : ∀ u v, IsDisc J.m u → IsDisc J.m v → J.all.testBit (place J.m u v) = true → S J.m D u + S J.m D v ≤ 2 * (X J.m D u * X J.m D v + Y J.m D u * Y J.m D v + R J.m D u * R J.m D v)

lemma cols_col (m a : ℕ) : cols m a = col (m + 4) fun u => if IsDisc m u then a else 0 := cols_eq m a

lemma rows_row (m a : ℕ) : rows m a = row (m + 4) fun v => if IsDisc m v then a else 0 := by
  rw [rows_eq, mul_comm, row, mul_num, row]; exact num_congr fun v _ => by split <;> simp

lemma top_eq : top = 2 ^ 127 := by norm_num [top]

lemma testBit_cols_top {v : ℕ} (hv : IsDisc m v) : (cols m top).testBit (128 * v + 127) = true := by
  rw [testBit_cols m top 127 top_lt (by norm_num), testBit_top]; simp [hv]

lemma off_eq (m : ℕ) : off m = mat (m + 4) fun _ _ => 2 ^ 127 := by
  have h : off m = Nat.mul (rep 128 ((m + 4) * (m + 4))) top := rfl
  rw [h, Nat.mul_eq, rep_eq (by norm_num), mul_comm, mul_num, mat_eq_num (by omega), top_eq]; exact num_congr fun _ _ => by simp

lemma mat_bound {F : ℕ → ℕ → ℕ} {b : ℕ} (h : ∀ u v, F u v < b) : ∀ u < m + 4, ∀ v < m + 4, F u v < b := fun u _ v _ => h u v

lemma mul_le_pow {a b i j : ℕ} (ha : a < 2 ^ i) (hb : b < 2 ^ j) : a * b ≤ 2 ^ (i + j) := by rw [pow_add]; exact Nat.mul_le_mul ha.le hb.le

/-- **One shape.** -/
theorem ok_sound {low : ℕ} (hd : ShapeDigits K J a D d) (hlow : low ≤ 2 ^ 24) (h : ok J low a d = true) : ShapeOK K J low a D := by
  unfold ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hp : a.p ≤ 2 ^ 17 := Nat.le_of_ble_eq_true h1
  have hq : a.q ≤ 2 ^ 17 := Nat.le_of_ble_eq_true h2
  obtain ⟨x, y, r, s, o, hc⟩ := coef_digits J.m K hp hq
  have hXX : ∀ u v, X J.m D u * X J.m D v ≤ 2 ^ 54 := fun u v => mul_le_pow (X_lt J.m D u) (X_lt J.m D v)
  have hYY : ∀ u v, Y J.m D u * Y J.m D v ≤ 2 ^ 50 := fun u v => mul_le_pow (Y_lt J.m D u) (Y_lt J.m D v)
  have hRR : ∀ u v, R J.m D u * R J.m D v ≤ 2 ^ 44 := fun u v => mul_le_pow (R_lt J.m D u) (R_lt J.m D v)
  have hS := S_lt J.m D
  have hR := R_lt J.m D
  have hY := Y_lt J.m D
  have eS : Nat.mul d.s (rows J.m 1) = mat (J.m + 4) fun u v => if IsDisc J.m v then S J.m D u else 0 := by
    rw [hd.s, Nat.mul_eq, rows_row, col_mul_row]; exact mat_congr fun u _ v _ => by split <;> simp
  have eS' : Nat.mul (cols J.m 1) d.s' = mat (J.m + 4) fun u v => if IsDisc J.m u then S J.m D v else 0 := by
    rw [hd.s', Nat.mul_eq, cols_col, col_mul_row]; exact mat_congr fun u _ v _ => by split <;> simp
  -- all contacts
  let F : ℕ → ℕ → ℕ := fun u v => 2 * (X J.m D u * X J.m D v + Y J.m D u * Y J.m D v + R J.m D u * R J.m D v) + halfAt x y r s J.m D u v + if IsDisc J.m v then o u else 0
  let G : ℕ → ℕ → ℕ := fun u v => (if IsDisc J.m u then S J.m D v else 0) + (if IsDisc J.m v then S J.m D u else 0) + if u < 3 then plus J.m D v else 0
  have key : ∀ u v, u < J.m + 4 → v < J.m + 4 → J.all.testBit (place J.m u v) = true → G u v ≤ F u v := fun u v hu hv hb => by
    refine le_of_test h5 ?_ (fun u _ v _ => ?_) (fun u _ v _ => ?_) hu hv hb
    · have e : Nat.mul 2 (Nat.add d.dots d.rads) = mat (J.m + 4) fun u v => 2 * (X J.m D u * X J.m D v + Y J.m D u * Y J.m D v + R J.m D u * R J.m D v) := by
        rw [Nat.add_eq, Nat.mul_eq, hd.dots, hd.rads, mat_add, mul_mat]
      rw [eS, eS', hd.base, hd.c, half_eq (K := K) (a := a) hc hd, rows_o hc, off_eq]
      simp only [Nat.add_eq, Nat.sub_eq] at e ⊢
      rw [e, mat_add, mat_add, mat_add, mat_add, mat_add]
    · have a1 := hXX u v
      have a2 := hYY u v
      have a3 := hRR u v
      have a4 := halfAt_lt hc D u v
      have a5 := (hc.lt u).2.2.2.2
      simp only [F]
      split <;> omega
    · have a1 := hS u
      have a2 := hS v
      have a3 := plus_lt J.m D v
      simp only [G]
      split <;> split <;> split <;> omega
  refine ⟨hp, hq, fun v => ?_, fun v hv => ?_, fun u hu v hv hb => ?_, fun u v hu hv hb => ?_⟩
  · -- the squares
    by_cases hv : IsDisc J.m v
    swap
    · simp [X, Y, S, R, piece_zero _ _ _ hv]
    have hv' : v < J.m + 4 := by have := hv.2; omega
    have h6 : d.dots &&& diag J.m J.m full = (Nat.mul d.s (rows J.m 1) + d.rads) &&& diag J.m J.m full := Nat.eq_of_beq_eq_true h3
    rw [eS, hd.dots, hd.rads, mat_add, diag_eq J.m J.m le_rfl] at h6
    have hfull : full = 2 ^ 128 - 1 := by norm_num [full]
    have b1 : ∀ u v, X J.m D u * X J.m D v + Y J.m D u * Y J.m D v < 2 ^ 128 := fun u v => by have := hXX u v; have := hYY u v; omega
    have b2 : ∀ u v, (if IsDisc J.m v then S J.m D u else 0) + R J.m D u * R J.m D v < 2 ^ 128 := fun u v => by have := hRR u v; have := hS u; split <;> omega
    have b3 : ∀ u v, (if u = v ∧ IsDisc J.m v then full else 0) < 2 ^ 128 := fun u v => by rw [hfull]; split <;> norm_num
    rw [mat_land (by omega) (mat_bound b1) (mat_bound b3), mat_land (by omega) (mat_bound b2) (mat_bound b3)] at h6
    have h7 := mat_inj (fun u _ v _ => Nat.and_lt_two_pow _ (b3 u v)) (fun u _ v _ => Nat.and_lt_two_pow _ (b3 u v)) h6 hv' hv'
    simp only [hv, and_self, ite_true, hfull, Nat.and_two_pow_sub_one_eq_mod] at h7
    rw [Nat.mod_eq_of_lt (b1 v v), Nat.mod_eq_of_lt (by have := b2 v v; rwa [ite_eq_left hv] at this)] at h7
    exact h7
  · -- not too far down
    have h6 := le_of_test_col (M := J.m + 4) (t := fun u => if IsDisc J.m u then 2 ^ 127 else 0) (f := fun u => Y J.m D u + if IsDisc J.m u then low else 0)
      (g := fun u => R J.m D u + if IsDisc J.m u then 2 ^ 22 else 0) (u := v) h4 ?_ (fun u _ => by split <;> norm_num) (fun u _ => by have := hY u; split <;> omega)
      (fun u _ => by
        have := hR u
        by_cases hu : IsDisc J.m u
        · simp only [hu, ite_true]; omega
        · simp only [R, piece_zero _ _ _ hu, hu, ite_false]; omega) (by have := hv.2; omega) (testBit_cols_top hv) (by have := hR v; split <;> omega)
    · simpa only [hv, ite_true] using h6
    · rw [hd.y, hd.r]
      simp only [Nat.add_eq, Nat.sub_eq, cols_col, top_eq, col, num_add]; rfl
  · -- contacts with outer nodes
    have h6 := key u v (by omega) (by have := hv.2; omega) hb
    have h7 := halfAt_cast hc D hu hv
    have h8 : ¬ IsDisc J.m u := fun h => by have := h.1; omega
    have z : ∀ t w, piece J.m D t w u = 0 := fun t w => piece_zero _ _ _ h8
    simp only [F, G, X, Y, R, S, z, h8, hv, hu, ite_true, ite_false, zero_mul, add_zero, mul_zero, zero_add] at h6
    have h9 : ((plus J.m D v : ℕ) : ℤ) ≤ ((halfAt x y r s J.m D u v + o u : ℕ) : ℤ) := by exact_mod_cast h6
    rw [h7] at h9; linarith
  · have h6 := key u v (by have := hu.2; omega) (by have := hv.2; omega) hb
    have h8 : ¬ u < 3 := by have := hu.1; omega
    simp only [F, G, halfAt_zero hc D hu.1, (hc.zero u hu.1).2.2.2.2, h8, hu, hv, ite_true, ite_false, add_zero] at h6
    linarith

/-! ### Two corners of a cell -/

/-- The bit of a contact of the disc `v` with an outer node. -/
lemma testBit_outer {c u v : ℕ} (hu : u < 3) (hv : IsDisc m v) (h : c.testBit (place m u v) = true) : (outer m c).testBit (128 * (u + (m + 4) * v) + 127) = true := by
  rw [outer_eq, testBit_mat (by omega) (by have := hv.2; omega) (by norm_num) fun u _ v _ => by split <;> norm_num]
  simp only [hu, hv, h, and_self, ite_true]
  exact Nat.testBit_two_pow_self

/-- The growth that `pairOK` uses, in the units of the conditions. -/
def growthAt (N : Need) (g : Check.Three) : ℕ → ℕ := dig3 (2 ^ 53 * g.a) (N.c₁ * g.b) (N.c₂ * g.c)

/-- The corrections in `fix`. -/
def fixAt (K : Kind) (N : Need) (low ε : ℕ) (a b : Param) : ℕ → ℕ :=
  match K with
  | .triangle => dig3 0 (low * gap a.q b.q) (low * gap a.p b.p)
  | .corner => dig3 (2 ^ 23 * (low * gap a.p b.p) + N.κ₀ * ε) (low * gap a.q b.q) (low * gap a.p b.p)
  | .gap => dig3 (N.κ₀ * ε) 0 (2 ^ 23 * (low * gap a.q b.q) + N.κ₂ * ε)

lemma fix_col (K : Kind) (N : Need) (low ε : ℕ) (a b : Param) (m : ℕ) : fix K N low ε a b = col (m + 4) (fixAt K N low ε a b) := by
  cases K <;> exact pack3_col _ _ _ m

/-- **The growth for two corners**: the sum of the mixed terms, with growth, is at least the correction. -/
theorem pairOK_sound {N : Need} {low ε : ℕ} {g : Check.Three} (hd : ShapeDigits K J a D d) (he : ShapeDigits K J b E e) (hap : a.p ≤ 2 ^ 17) (haq : a.q ≤ 2 ^ 17) (hbp : b.p ≤ 2 ^ 17) (hbq : b.q ≤ 2 ^ 17)
    (hg : ∀ u, growthAt N g u < 2 ^ 120) (hf : ∀ u, fixAt K N low ε a b u < 2 ^ 120) (h : pairOK K J N low ε g a b d e = true) {u v : ℕ} (hu : u < 3) (hv : IsDisc J.m v)
    (hb : J.all.testBit (place J.m u v) = true) : (fixAt K N low ε a b u : ℤ) ≤ (lin K a u).at J.m E v + (lin K b u).at J.m D v + growthAt N g u := by
  obtain ⟨x, y, r, s, o, hc⟩ := coef_digits J.m K hap haq
  obtain ⟨x', y', r', s', o', hc'⟩ := coef_digits J.m K hbp hbq
  have h1 : Nat.add (Nat.add d.c.o e.c.o) (pack3 (Nat.mul 0x20000000000000 g.a) (Nat.mul N.c₁ g.b) (Nat.mul N.c₂ g.c)) = col (J.m + 4) fun u => o u + o' u + growthAt N g u := by
    rw [hd.c, he.c, hc.ho, hc'.ho, pack3_col _ _ _ J.m]
    simp only [Nat.add_eq, col, num_add]; rfl
  let F : ℕ → ℕ → ℕ := fun u v => halfAt x y r s J.m E u v + halfAt x' y' r' s' J.m D u v + if IsDisc J.m v then o u + o' u + growthAt N g u else 0
  let G : ℕ → ℕ → ℕ := fun u v => (if IsDisc J.m v then fixAt K N low ε a b u else 0) + ((if u < 3 then plus J.m D v else 0) + if u < 3 then plus J.m E v else 0)
  have key : G u v ≤ F u v := by
    refine le_of_test (M := J.m + 4) h ?_ (fun u _ v _ => ?_) (fun u _ v _ => ?_) (by omega) (by have := hv.2; omega) (testBit_outer hu hv hb)
    · have h2 : rows J.m (Nat.add (Nat.add d.c.o e.c.o) (pack3 (Nat.mul 0x20000000000000 g.a) (Nat.mul N.c₁ g.b) (Nat.mul N.c₂ g.c))) = mat (J.m + 4) fun u v => if IsDisc J.m v then o u + o' u + growthAt N g u else 0 := by
        rw [h1, rows_col]
      have h3 : rows J.m (fix K N low ε a b) = mat (J.m + 4) fun u v => if IsDisc J.m v then fixAt K N low ε a b u else 0 := by rw [fix_col K N low ε a b J.m, rows_col]
      have h4 : half d.c e = mat (J.m + 4) (halfAt x y r s J.m E) := by rw [hd.c]; exact half_eq hc he
      have h5 : half e.c d = mat (J.m + 4) (halfAt x' y' r' s' J.m D) := by rw [he.c]; exact half_eq hc' hd
      rw [h2, h3, h4, h5, hd.base, he.base, off_eq]
      simp only [Nat.add_eq, Nat.sub_eq, mat_add]
      rfl
    · have a1 := halfAt_lt hc E u v
      have a2 := halfAt_lt hc' D u v
      have a3 := (hc.lt u).2.2.2.2
      have a4 := (hc'.lt u).2.2.2.2
      have a5 := hg u
      simp only [F]; split <;> omega
    · have a1 := plus_lt J.m D v
      have a2 := plus_lt J.m E v
      have a3 := hf u
      simp only [G]; split <;> split <;> omega
  have h7 := halfAt_cast hc E hu hv
  have h8 := halfAt_cast hc' D hu hv
  simp only [F, G, hu, hv, ite_true] at key
  have h9 : ((fixAt K N low ε a b u + (plus J.m D v + plus J.m E v) : ℕ) : ℤ) ≤ ((halfAt x y r s J.m E u v + o u : ℕ) : ℤ) + ((halfAt x' y' r' s' J.m D u v + o' u : ℕ) : ℤ) + growthAt N g u := by
    exact_mod_cast le_trans key (le_of_eq (by ring))
  rw [h7, h8] at h9; push_cast at h9; linarith

/-- The disc `v` touches a node with curvature. -/
def Curved (K : Kind) (J : Job) (v : ℕ) : Prop :=
  match K with
  | .triangle => False
  | .corner => J.all.testBit (place J.m 0 v) = true
  | .gap => J.all.testBit (place J.m 0 v) = true ∨ J.all.testBit (place J.m 2 v) = true

/-- The mask of `apart`. -/
lemma testBit_curved {K : Kind} {J : Job} (hK : K ≠ .triangle) {v : ℕ} (hv : IsDisc J.m v) (h : Curved K J v) :
    (Nat.mul (curved K (outer J.m J.all) &&& rows J.m top) (rep 128 (J.m + 3))
      &&& diag J.m J.m top).testBit (128 * (v + (J.m + 4) * v) + 127) = true := by
  have hv' : v < J.m + 4 := by have := hv.2; omega
  set c : ℕ := curved K (outer J.m J.all) with hc
  -- the bit in the first column
  have h1 : c.testBit (128 * ((J.m + 4) * v) + 127) = true := by
    have a0 : J.all.testBit (place J.m 0 v) = true → (outer J.m J.all).testBit (128 * ((J.m + 4) * v) + 127) = true := fun h => by simpa using testBit_outer (by norm_num) hv h
    have a2 : J.all.testBit (place J.m 2 v) = true → (outer J.m J.all).testBit (256 + (128 * ((J.m + 4) * v) + 127)) = true := fun h => by
      have := testBit_outer (by norm_num) hv h
      rwa [show 128 * (2 + (J.m + 4) * v) + 127 = 256 + (128 * ((J.m + 4) * v) + 127) by ring] at this
    match K, hK, hc with
    | .corner, _, hc => rw [hc]; exact a0 h
    | .gap, _, hc =>
      rw [hc]
      show (outer J.m J.all ||| outer J.m J.all >>> 256).testBit _ = true
      rw [Nat.testBit_or, Nat.testBit_shiftRight]
      rcases h with h | h
      · rw [a0 h, Bool.true_or]
      · rw [a2 h, Bool.or_true]
  -- the first column as digits
  have h2 : c &&& rows J.m top = row (J.m + 4) fun w => if IsDisc J.m w ∧ c.testBit (128 * ((J.m + 4) * w) + 127) = true then 2 ^ 127 else 0 := by
    have hlt : ∀ w < J.m + 4, (if IsDisc J.m w then 2 ^ 127 else 0) < 2 ^ (128 * (J.m + 4)) := fun w _ => by
      have : (2 : ℕ) ^ 127 < 2 ^ (128 * (J.m + 4)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      split
      · exact this
      · positivity
    rw [rows_row, top_eq, row, land_num (by omega) c hlt, row]
    refine num_congr fun w _ => ?_
    by_cases hw : IsDisc J.m w
    · simp only [hw, ite_true, true_and]
      rw [Nat.and_two_pow, Nat.testBit_shiftRight, show 128 * (J.m + 4) * w = 128 * ((J.m + 4) * w) by ring]
      by_cases hc : c.testBit (128 * ((J.m + 4) * w) + 127) = true <;> simp [hc]
    · simp [hw]
  have h3 : Nat.mul (c &&& rows J.m top) (rep 128 (J.m + 3)) = mat (J.m + 4) fun u w => if u < J.m + 3 ∧ IsDisc J.m w ∧ c.testBit (128 * ((J.m + 4) * w) + 127) = true then 2 ^ 127 else 0 := by
    have := rep_col J.m 1
    rw [mul_one] at this
    rw [h2, this, Nat.mul_eq, mul_comm, col_mul_row]
    refine mat_congr fun u _ w _ => ?_
    by_cases hu : u < J.m + 3 <;> simp [hu]
  show ((Nat.mul (c &&& rows J.m top) (rep 128 (J.m + 3))) &&& diag J.m J.m top).testBit _ = true
  rw [h3, diag_eq J.m J.m le_rfl, Nat.testBit_and, testBit_mat hv' hv' (by norm_num) fun u _ v _ => by split <;> norm_num, testBit_mat hv' hv' (by norm_num) fun u _ v _ => by split <;> [exact top_lt; norm_num]]
  simp only [hv.2, hv, h1, and_self, ite_true, top_eq, Nat.testBit_two_pow_self, Bool.and_self]

/-- **The difference of two discs** at a node with curvature. -/
theorem apart_sound {ε : ℕ} (hd : ShapeDigits K J a D d) (he : ShapeDigits K J b E e) (hε : ε ≤ 2 ^ 60) (h : apart K J ε d e = true) {v : ℕ} (hv : IsDisc J.m v) (hb : Curved K J v) :
    2 * (X J.m D v * X J.m E v + Y J.m D v * Y J.m E v) ≤ S J.m D v + S J.m E v + 2 * (R J.m D v * R J.m E v) + ε := by
  have hv' : v < J.m + 4 := by have := hv.2; omega
  have hK : K ≠ .triangle := by rintro rfl; exact hb
  let F : ℕ → ℕ → ℕ := fun u v => (if IsDisc J.m v then S J.m D u + S J.m E u else 0) + 2 * (R J.m D u * R J.m E v) + if u = v ∧ IsDisc J.m v then ε else 0
  let G : ℕ → ℕ → ℕ := fun u v => 2 * (X J.m D u * X J.m E v + Y J.m D u * Y J.m E v)
  have h' : test (Nat.sub (Nat.add (off J.m) (Nat.add (Nat.add (Nat.mul (rows J.m 1) (Nat.add d.s e.s)) (Nat.mul 2 (Nat.mul d.r e.r'))) (diag J.m J.m ε))) (Nat.mul 2 (Nat.add (Nat.mul d.x e.x') (Nat.mul d.y e.y'))))
      (Nat.mul (curved K (outer J.m J.all) &&& rows J.m top) (rep 128 (J.m + 3)) &&& diag J.m J.m top) = true := by
    cases K
    · exact absurd rfl hK
    · exact h
    · exact h
  have key : G v v ≤ F v v := by
    refine le_of_test (M := J.m + 4) h' ?_ (fun u _ v _ => ?_) (fun u _ v _ => ?_) hv' hv' (testBit_curved hK hv hb)
    · have h1 : Nat.mul (rows J.m 1) (Nat.add d.s e.s) = mat (J.m + 4) fun u v => if IsDisc J.m v then S J.m D u + S J.m E u else 0 := by
        rw [hd.s, he.s, rows_row, Nat.mul_eq, Nat.add_eq, col, col, num_add, ← col, mul_comm, col_mul_row]; exact mat_congr fun u _ v _ => by split <;> simp
      rw [h1, hd.r, he.r', hd.x, he.x', hd.y, he.y', diag_eq J.m J.m le_rfl, off_eq]
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, col_mul_row, mul_mat, mat_add]
      rfl
    · have a1 := S_lt J.m D u
      have a2 := S_lt J.m E u
      have a3 := mul_le_pow (R_lt J.m D u) (R_lt J.m E v)
      simp only [F]; split <;> split <;> omega
    · have a1 := mul_le_pow (X_lt J.m D u) (X_lt J.m E v)
      have a2 := mul_le_pow (Y_lt J.m D u) (Y_lt J.m E v)
      simp only [G]; omega
  simpa only [F, G, hv, ite_true, and_self] using key

end Packed

end Cores

end Malfatti
