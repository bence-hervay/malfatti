import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Packed.Check

/-!
# Numbers with digits

The numbers of `Packed.Check` have digits of 128 bits. `num s f n` is the number with the digits `f 0, …, f (n - 1)` at multiples of `s` bits, `mat M f` the number with the digit `f u v` at the place `u + M v`.
Sums, products and `land` of such numbers have again digits, and here are the rules for them. `le_of_test`: what a test says about the digits.
-/

namespace Malfatti

namespace Cores

namespace Packed

open Finset

/-! ### Digits -/

/-- The number with the digits `f 0, …, f (n - 1)` at multiples of `s` bits. -/
def num (s : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * 2 ^ (s * i)

variable {s n m k M : ℕ} {f g : ℕ → ℕ}

lemma num_succ (s : ℕ) (f : ℕ → ℕ) (n : ℕ) : num s f (n + 1) = 2 ^ (s * n) * f n + num s f n := by rw [num, sum_range_succ, num]; ring

lemma num_congr (h : ∀ i < n, f i = g i) : num s f n = num s g n := sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

lemma num_lt (h : ∀ i < n, f i < 2 ^ s) : num s f n < 2 ^ (s * n) := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    rw [num_succ]
    have h1 := ih fun i hi => h i (by omega)
    have h2 := Nat.mul_le_mul_left (2 ^ (s * n)) (h n (by omega))
    have h3 : 2 ^ (s * (n + 1)) = 2 ^ (s * n) * 2 ^ s := by rw [← pow_add]; ring_nf
    rw [h3]
    calc _ < 2 ^ (s * n) * f n + 2 ^ (s * n) := by omega
      _ = 2 ^ (s * n) * (f n).succ := by rw [Nat.mul_succ]
      _ ≤ _ := h2

/-- The bits of a number are the bits of its digits. -/
lemma testBit_num (hs : 0 < s) (h : ∀ i < n, f i < 2 ^ s) (p : ℕ) : (num s f n).testBit p = (decide (p / s < n) && (f (p / s)).testBit (p % s)) := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    have ih := ih fun i hi => h i (by omega)
    rw [num_succ, Nat.testBit_two_pow_mul_add _ (num_lt fun i hi => h i (by omega)), ih]
    have hp : p / s < n ↔ p < s * n := by rw [Nat.div_lt_iff_lt_mul hs, mul_comm]
    by_cases h1 : p < s * n
    · have : p / s < n := hp.2 h1
      simp [h1, this, Nat.lt_succ_of_lt this]
    · have h2 : ¬ p / s < n := fun h => h1 (hp.1 h)
      rw [ite_eq_right h1]
      by_cases h3 : p / s = n
      · have h4 : p - s * n = p % s := by rw [← h3]; have := Nat.div_add_mod p s; omega
        rw [h4, h3]; simp
      · have h4 : ¬ p / s < n + 1 := by omega
        rw [decide_eq_false h4, Bool.false_and]
        refine Nat.testBit_lt_two_pow (lt_of_lt_of_le (h n (by omega)) (Nat.pow_le_pow_right (by norm_num) ?_))
        have h5 : n + 1 ≤ p / s := by omega
        have h6 := (Nat.le_div_iff_mul_le hs).1 h5
        have h7 : (n + 1) * s = s * n + s := by ring
        omega

lemma testBit_num_add {i j : ℕ} (hj : j < s) (h : ∀ i < n, f i < 2 ^ s) : (num s f n).testBit (s * i + j) = (decide (i < n) && (f i).testBit j) := by
  have hs : 0 < s := by omega
  have h1 : (s * i + j) / s = i := by rw [Nat.mul_add_div hs, Nat.div_eq_of_lt hj, add_zero]
  have h2 : (s * i + j) % s = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [testBit_num hs h, h1, h2]

/-- Two numbers are equal if all their bits are. The bits are given by the place of the digit and the place in the digit. -/
lemma eq_of_bits {a b : ℕ} (hs : 0 < s) (h : ∀ i, ∀ j < s, a.testBit (s * i + j) = b.testBit (s * i + j)) : a = b :=
  Nat.eq_of_testBit_eq fun p => by have := h (p / s) (p % s) (Nat.mod_lt _ hs); rwa [Nat.div_add_mod] at this

/-- `land` of any number with a number with digits: every digit of the second number cuts out the same digit of the first one. -/
lemma land_num (hs : 0 < s) (a : ℕ) (h : ∀ i < n, f i < 2 ^ s) : a &&& num s f n = num s (fun i => (a >>> (s * i)) &&& f i) n := by
  refine eq_of_bits hs fun i j hj => ?_
  rw [Nat.testBit_and, testBit_num_add hj h, testBit_num_add hj fun i hi => Nat.and_lt_two_pow _ (h i hi), Nat.testBit_and, Nat.testBit_shiftRight]
  cases decide (i < n) <;> simp

lemma num_land_num (hs : 0 < s) (hf : ∀ i < n, f i < 2 ^ s) (hg : ∀ i < n, g i < 2 ^ s) : num s f n &&& num s g n = num s (fun i => f i &&& g i) n := by
  refine eq_of_bits hs fun i j hj => ?_
  rw [Nat.testBit_and, testBit_num_add hj hg, testBit_num_add hj hf, testBit_num_add hj fun i hi => Nat.and_lt_two_pow _ (hg i hi), Nat.testBit_and]
  cases decide (i < n) <;> simp

/-- The digits of a number. -/
lemma num_digit (h : ∀ i < n, f i < 2 ^ s) {i : ℕ} (hi : i < n) : (num s f n >>> (s * i)) % 2 ^ s = f i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < s
  · rw [testBit_num_add hj h]; simp [hj, hi]
  · rw [decide_eq_false hj, Bool.false_and, Nat.testBit_lt_two_pow]
    exact (h i hi).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma num_inj (hf : ∀ i < n, f i < 2 ^ s) (hg : ∀ i < n, g i < 2 ^ s) (h : num s f n = num s g n) {i : ℕ} (hi : i < n) : f i = g i := by
  rw [← num_digit hf hi, h, num_digit hg hi]

lemma num_add (s : ℕ) (f g : ℕ → ℕ) (n : ℕ) : num s f n + num s g n = num s (fun i => f i + g i) n := by
  simp only [num, ← sum_add_distrib, add_mul]

lemma mul_num (c s : ℕ) (f : ℕ → ℕ) (n : ℕ) : c * num s f n = num s (fun i => c * f i) n := by
  simp only [num, mul_sum, mul_assoc]

lemma num_sub (h : ∀ i < n, g i ≤ f i) : num s f n - num s g n = num s (fun i => f i - g i) n := by
  have : num s f n = num s (fun i => f i - g i) n + num s g n := by rw [num_add]; exact num_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm
  rw [this, Nat.add_sub_cancel]

/-- `2 ^ (s i)` is `1` modulo `2 ^ s - 1`. -/
lemma pow_modEq (s i : ℕ) : 2 ^ (s * i) ≡ 1 [MOD 2 ^ s - 1] := by
  have h : 2 ^ s ≡ 1 [MOD 2 ^ s - 1] := ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).2 dvd_rfl).symm
  rw [pow_mul]; simpa using h.pow i

/-- **The sum of the digits.** -/
lemma total_num (h : ∑ i ∈ range n, f i < 2 ^ s - 1) : total s (num s f n) = ∑ i ∈ range n, f i := by
  have h1 : num s f n ≡ ∑ i ∈ range n, f i [MOD 2 ^ s - 1] := by
    unfold num
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      exact ih.add (by simpa using (pow_modEq s n).mul_left (f n))
  exact Eq.trans h1 (Nat.mod_eq_of_lt h)

lemma rep_eq (hs : 0 < s) (n : ℕ) : rep s n = num s (fun _ => 1) n := by
  have h : 2 ≤ 2 ^ s := by calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hs
  have := Nat.geomSum_eq h n
  simp only [num, one_mul]
  rw [rep]
  show (2 ^ (s * n) - 1) / (2 ^ s - 1) = _
  rw [pow_mul, ← this]
  exact sum_congr rfl fun i _ => by rw [pow_mul]

/-! ### A matrix of digits -/

/-- The number with the digit `f u v` at the place `u + M v`. -/
def mat (M : ℕ) (f : ℕ → ℕ → ℕ) : ℕ := ∑ v ∈ range M, ∑ u ∈ range M, f u v * 2 ^ (128 * (u + M * v))

/-- The first row: digits for the columns. -/
def col (M : ℕ) (f : ℕ → ℕ) : ℕ := num 128 f M

/-- The first column: digits for the rows. -/
def row (M : ℕ) (f : ℕ → ℕ) : ℕ := num (128 * M) f M

variable {F G : ℕ → ℕ → ℕ}

lemma mat_congr (h : ∀ u < M, ∀ v < M, F u v = G u v) : mat M F = mat M G :=
  sum_congr rfl fun v hv => sum_congr rfl fun u hu => by rw [h u (mem_range.1 hu) v (mem_range.1 hv)]

lemma col_mul_row (M : ℕ) (f g : ℕ → ℕ) : col M f * row M g = mat M fun u v => f u * g v := by
  simp only [col, row, num, mat, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [show 128 * (u + M * v) = 128 * u + 128 * M * v by ring, pow_add]; ring

lemma mat_add (M : ℕ) (F G : ℕ → ℕ → ℕ) : mat M F + mat M G = mat M fun u v => F u v + G u v := by
  simp only [mat, ← sum_add_distrib, add_mul]

lemma mul_mat (c M : ℕ) (F : ℕ → ℕ → ℕ) : c * mat M F = mat M fun u v => c * F u v := by
  simp only [mat, mul_sum, mul_assoc]

/-- The digits in one line. -/
lemma mat_eq_num (hM : 0 < M) (F : ℕ → ℕ → ℕ) : mat M F = num 128 (fun p => F (p % M) (p / M)) (M * M) := by
  have : ∀ n, ∑ v ∈ range n, ∑ u ∈ range M, F u v * 2 ^ (128 * (u + M * v)) = num 128 (fun p => F (p % M) (p / M)) (M * n) := by
    intro n
    induction n with
    | zero => simp [num]
    | succ n ih =>
      rw [sum_range_succ, ih, num, num, Nat.mul_succ, sum_range_add]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      have hu := mem_range.1 hu
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mul_add_div hM, Nat.div_eq_of_lt hu, add_zero, add_comm (M * n) u]
  exact this M

lemma place_lt {u v : ℕ} (hu : u < M) (hv : v < M) : u + M * v < M * M := by
  calc u + M * v < M + M * v := by omega
    _ = M * (v + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hv

lemma place_mod {u v : ℕ} (hu : u < M) : (u + M * v) % M = u := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

lemma place_div {u v : ℕ} (hu : u < M) : (u + M * v) / M = v := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hu, zero_add]

/-- All digits of the line are small if those of the matrix are. -/
lemma line_lt {b : ℕ} (hM : 0 < M) (h : ∀ u < M, ∀ v < M, F u v < b) : ∀ p < M * M, F (p % M) (p / M) < b := fun _ hp =>
  h _ (Nat.mod_lt _ hM) _ (Nat.div_lt_of_lt_mul hp)

lemma testBit_mat {u v j : ℕ} (hu : u < M) (hv : v < M) (hj : j < 128) (h : ∀ u < M, ∀ v < M, F u v < 2 ^ 128) :
    (mat M F).testBit (128 * (u + M * v) + j) = (F u v).testBit j := by
  have hM : 0 < M := by omega
  rw [mat_eq_num hM, testBit_num_add hj (line_lt hM h), decide_eq_true (place_lt hu hv), Bool.true_and, place_mod hu, place_div hu]

lemma mat_land (hM : 0 < M) (hF : ∀ u < M, ∀ v < M, F u v < 2 ^ 128) (hG : ∀ u < M, ∀ v < M, G u v < 2 ^ 128) :
    mat M F &&& mat M G = mat M fun u v => F u v &&& G u v := by
  rw [mat_eq_num hM, mat_eq_num hM, mat_eq_num hM, num_land_num (by norm_num) (line_lt hM hF) (line_lt hM hG)]

lemma mat_inj (hF : ∀ u < M, ∀ v < M, F u v < 2 ^ 128) (hG : ∀ u < M, ∀ v < M, G u v < 2 ^ 128) (h : mat M F = mat M G) {u v : ℕ} (hu : u < M) (hv : v < M) : F u v = G u v := by
  have hM : 0 < M := by omega
  rw [mat_eq_num hM, mat_eq_num hM] at h
  have := num_inj (line_lt hM hF) (line_lt hM hG) h (place_lt hu hv)
  simpa only [place_mod hu, place_div hu] using this

/-- A digit with the highest bit. -/
lemma le_of_testBit {a : ℕ} (h : a.testBit 127 = true) : 2 ^ 127 ≤ a := Nat.ge_two_pow_of_testBit h

lemma testBit_of_test {a mask : ℕ} (h : test a mask = true) {p : ℕ} (hp : mask.testBit p = true) : a.testBit p = true := by
  have h1 : a &&& mask = mask := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (Nat.testBit · p) h1
  simp only [Nat.testBit_and, hp, Bool.and_true] at h2
  exact h2

/-- **A test**: at every place of the mask, the digit that is added is at least the digit that is subtracted. -/
lemma le_of_test {a mask : ℕ} (h : test a mask = true) (ha : a = mat M (fun _ _ => 2 ^ 127) + mat M F - mat M G) (hF : ∀ u < M, ∀ v < M, F u v < 2 ^ 127) (hG : ∀ u < M, ∀ v < M, G u v < 2 ^ 127)
    {u v : ℕ} (hu : u < M) (hv : v < M) (hm : mask.testBit (128 * (u + M * v) + 127) = true) : G u v ≤ F u v := by
  have hM : 0 < M := by omega
  have h1 := testBit_of_test h hm
  have h2 : a = mat M fun u v => 2 ^ 127 + F u v - G u v := by
    rw [ha, mat_add, mat_eq_num hM, mat_eq_num hM, mat_eq_num hM, num_sub fun p hp => ?_]
    have := line_lt hM hG p hp
    omega
  have h128 : (2 : ℕ) ^ 128 = 2 ^ 127 + 2 ^ 127 := by norm_num
  have h5 : ∀ u < M, ∀ v < M, 2 ^ 127 + F u v - G u v < 2 ^ 128 := fun u hu v hv => by have := hF u hu v hv; omega
  rw [h2, testBit_mat hu hv (by norm_num) h5] at h1
  have h3 := le_of_testBit h1
  have h4 := hG u hu v hv
  omega

/-- The same for one row of digits. `t`: where `2¹²⁷` was added. -/
lemma le_of_test_col {a mask : ℕ} {t : ℕ → ℕ} (h : test a mask = true) (ha : a = col M t + col M f - col M g) (ht : ∀ u < M, t u ≤ 2 ^ 127) (hf : ∀ u < M, f u < 2 ^ 127)
    (hg : ∀ u < M, g u ≤ t u + f u) {u : ℕ} (hu : u < M) (hm : mask.testBit (128 * u + 127) = true) (hgu : g u < 2 ^ 127) : g u ≤ f u := by
  have h1 := testBit_of_test h hm
  have h2 : a = col M fun u => t u + f u - g u := by
    rw [ha, col, col, num_add, col, num_sub hg]; rfl
  have h128 : (2 : ℕ) ^ 128 = 2 ^ 127 + 2 ^ 127 := by norm_num
  have h5 : ∀ u < M, t u + f u - g u < 2 ^ 128 := fun u hu => by have := hf u hu; have := ht u hu; omega
  rw [h2, col, testBit_num_add (by norm_num) h5, decide_eq_true hu, Bool.true_and] at h1
  have h3 := le_of_testBit h1
  have h4 := ht u hu
  have h6 := hg u hu
  omega

end Packed

end Cores

end Malfatti
