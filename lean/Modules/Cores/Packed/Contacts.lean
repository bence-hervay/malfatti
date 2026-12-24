import Modules.Cores.Packed.Digits
import Modules.Cores.Assemble

/-!
# The contacts as bits

`fits_sound`: if `fits` says `true`, every contact is a bit of `Job.all`, at the place of its node and its disc, and the core and the trees make sense.
-/

namespace Malfatti

namespace Cores

namespace Packed

open Check (Tree)

variable {m : ℕ}

/-- `n` digits `1` -/
def rep' (s n : ℕ) : ℕ := num s (fun _ => 1) n

/-- The place of the highest bit for the node `u` and the disc with the node `v`. -/
def place (m u v : ℕ) : ℕ := 128 * (u + (m + 4) * v) + 127

/-! ### Which bits can be there -/

lemma testBit_top (j : ℕ) : top.testBit j = decide (j = 127) := by
  have : top = 2 ^ 127 := by norm_num [top]
  rw [this, Nat.testBit_two_pow]; simp [eq_comm]

/-- The same digit `1` at the places `a, …, a + m - 1`. -/
lemma num_window (s a m : ℕ) : num s (fun i => if a ≤ i ∧ i < a + m then 1 else 0) (a + m + 1) = rep' s m * 2 ^ (s * a) := by
  rw [num, rep', num, Finset.sum_range_succ, Finset.sum_range_add, Finset.sum_mul, Finset.sum_eq_zero, zero_add]
  · simp only [lt_irrefl, and_false, ite_false, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [ite_eq_left ⟨by omega, by omega⟩, Nat.mul_add, pow_add]; ring
  · intro i hi
    have hi := Finset.mem_range.1 hi
    rw [ite_eq_right (by omega), zero_mul]

/-- The nodes `v` that are discs. -/
def IsDisc (m v : ℕ) : Prop := 3 ≤ v ∧ v < m + 3

instance (m v : ℕ) : Decidable (IsDisc m v) := inferInstanceAs (Decidable (_ ∧ _))

lemma cols_eq (m a : ℕ) : cols m a = col (m + 4) fun u => if IsDisc m u then a else 0 := by
  have h1 : cols m a = rep 128 m * 2 ^ (128 * 3) * a := rfl
  have h2 := num_window 128 3 m
  rw [show 3 + m + 1 = m + 4 by ring] at h2
  rw [h1, rep_eq (by norm_num), ← rep', ← h2, mul_comm, mul_num, col]
  refine num_congr fun i _ => ?_
  simp only [IsDisc, add_comm m 3]
  split <;> simp

set_option exponentiation.threshold 400 in
lemma rows_eq (m a : ℕ) : rows m a = row (m + 4) (fun v => if IsDisc m v then 1 else 0) * a := by
  have h1 : rows m a = rep (128 * (m + 4)) m * 2 ^ (384 * (m + 4)) * a := by simp only [rows, Nat.mul_eq, Nat.pow_eq, Nat.add_eq]
  have h2 := num_window (128 * (m + 4)) 3 m
  rw [show 3 + m + 1 = m + 4 by ring, show 128 * (m + 4) * 3 = 384 * (m + 4) by ring] at h2
  rw [h1, rep_eq (show 0 < 128 * (m + 4) by omega), ← rep', ← h2, row]
  simp only [IsDisc, add_comm m 3]

/-- `rows m a` for a number with digits. -/
lemma rows_col (m : ℕ) (f : ℕ → ℕ) : rows m (col (m + 4) f) = mat (m + 4) fun u v => if IsDisc m v then f u else 0 := by
  rw [rows_eq, mul_comm, col_mul_row]
  exact mat_congr fun u _ v _ => by split <;> simp

/-- A number with at most `m + 3` digits, as a number with `m + 4` digits. -/
lemma rep_col (m a : ℕ) : rep 128 (m + 3) * a = col (m + 4) fun u => if u < m + 3 then a else 0 := by
  rw [rep_eq (by norm_num), col, num, num, show m + 4 = (m + 3) + 1 by ring, Finset.sum_range_succ _ (m + 3), Finset.sum_mul]
  simp only [lt_irrefl, ite_false, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]; ring

lemma top_lt : top < 2 ^ 128 := by norm_num [top]

/-- The bits for contacts. -/
lemma testBit_contacts {u v j : ℕ} (hu : u < m + 4) (hv : v < m + 4) (hj : j < 128) :
    (rows m (rep 128 (m + 3) * top)).testBit (128 * (u + (m + 4) * v) + j) = decide (j = 127 ∧ u < m + 3 ∧ IsDisc m v) := by
  rw [rep_col, rows_col, testBit_mat hu hv hj fun u _ v _ => by split <;> [split; skip] <;> first | exact top_lt | positivity]
  by_cases h1 : IsDisc m v
  · by_cases h2 : u < m + 3
    · simp [h1, h2, testBit_top]
    · simp [h1, h2]
  · simp [h1]

lemma testBit_cols (m a j : ℕ) (ha : a < 2 ^ 128) (hj : j < 128) (u : ℕ) : (cols m a).testBit (128 * u + j) = (decide (IsDisc m u) && a.testBit j) := by
  rw [cols_eq, col, testBit_num_add hj fun u _ => by split; exacts [ha, by positivity]]
  by_cases h : IsDisc m u
  · have : u < m + 4 := by have := h.2; omega
    simp [h, this]
  · simp [h]

/-- No bits but the highest ones in the matrix for contacts. -/
lemma testBit_contacts_low (m u : ℕ) {j : ℕ} (hj : j < 127) : (rows m (rep 128 (m + 3) * top)).testBit (128 * u + j) = false := by
  rw [rep_col, rows_col, mat_eq_num (by omega), testBit_num_add (by omega) fun p _ => by split <;> [split; skip] <;> first | exact top_lt | positivity]
  have h : top.testBit j = false := by rw [testBit_top]; exact decide_eq_false (by omega)
  split <;> [split; skip] <;> simp [h]

lemma allowed_one (m u : ℕ) : (allowed m).testBit (128 * u + 1) = decide (u < m + 3) := by
  have h : allowed m = rows m (rep 128 (m + 3) * top) ||| (rep 128 (m + 3) * 2 ||| cols m 4) := rfl
  rw [h, Nat.testBit_or, Nat.testBit_or, testBit_contacts_low m u (by norm_num), testBit_cols m 4 1 (by norm_num) (by norm_num), rep_col, col,
    testBit_num_add (by norm_num) fun u _ => by split <;> norm_num]
  have h4 : Nat.testBit 4 1 = false := by decide
  have h2 : Nat.testBit 2 1 = true := by decide
  by_cases hu : u < m + 3
  · simp [hu, h4, h2, Nat.lt_succ_of_lt hu]
  · simp [hu, h4]

lemma allowed_two (m u : ℕ) : (allowed m).testBit (128 * u + 2) = decide (IsDisc m u) := by
  have h : allowed m = rows m (rep 128 (m + 3) * top) ||| (rep 128 (m + 3) * 2 ||| cols m 4) := rfl
  rw [h, Nat.testBit_or, Nat.testBit_or, testBit_contacts_low m u (by norm_num), testBit_cols m 4 2 (by norm_num) (by norm_num), rep_col, col,
    testBit_num_add (by norm_num) fun u _ => by split <;> norm_num]
  have h4 : Nat.testBit 4 2 = true := by decide
  have h2 : Nat.testBit 2 2 = false := by decide
  have : (if u < m + 3 then 2 else 0 : ℕ).testBit 2 = false := by split <;> simp [h2]
  simp [this, h4]

/-! ### Bits of lists -/

/-- All bits of `a` are bits of `b`. -/
def Sub (a b : ℕ) : Prop := ∀ p, a.testBit p = true → b.testBit p = true

lemma Sub.refl (a : ℕ) : Sub a a := fun _ h => h
lemma Sub.left {a b c : ℕ} (h : Sub a b) : Sub a (Nat.lor b c) := fun p hp => by rw [show Nat.lor b c = b ||| c from rfl, Nat.testBit_or, h p hp, Bool.true_or]
lemma Sub.right {a b c : ℕ} (h : Sub a c) : Sub a (Nat.lor b c) := fun p hp => by rw [show Nat.lor b c = b ||| c from rfl, Nat.testBit_or, h p hp, Bool.or_true]

lemma edges_sub (m : ℕ) : ∀ (l : List (ℕ × ℕ)), ∀ e ∈ l, Sub (contact m e.1 e.2) (edges m l)
  | e :: l, e', h => by
    show Sub _ (Nat.lor (edges m l) (contact m e.1 e.2))
    rcases List.mem_cons.1 h with rfl | h
    · exact (Sub.refl _).right
    · exact (edges_sub m l e' h).left

lemma tree_sub (m : ℕ) : ∀ (t : Tree) (p q s : ℕ), ∀ e ∈ t.contacts p q s, Sub (contact m e.1 (e.2 + 3)) (tree m t p q s)
  | .leaf i, p, q, s, e, h => by
    simp only [Tree.contacts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact (Sub.refl _).left
    · exact (Sub.refl _).left.right
    · exact (Sub.refl _).right.right
  | .node i a b c, p, q, s, e, h => by
    simp only [Tree.contacts, List.mem_cons, List.mem_append] at h
    rcases h with rfl | rfl | rfl | h | h | h
    · exact (Sub.refl _).left.left
    · exact (Sub.refl _).left.right.left
    · exact (Sub.refl _).right.right.left
    · exact (tree_sub m a _ _ _ e h).left.right
    · exact (tree_sub m b _ _ _ e h).left.right.right
    · exact (tree_sub m c _ _ _ e h).right.right.right

lemma faces_sub (m : ℕ) : ∀ (l : List (ℕ × ℕ × ℕ)) (F : List Tree), ∀ e ∈ (l.zip F).flatMap fun x => x.2.contacts x.1.1 x.1.2.1 x.1.2.2, Sub (contact m e.1 (e.2 + 3)) (faces m l F)
  | [], F, e, h => by simp at h
  | _ :: _, [], e, h => by simp at h
  | t :: l, T :: F, e, h => by
    rw [List.zip_cons_cons, List.flatMap_cons, List.mem_append] at h
    rcases h with h | h
    · exact (tree_sub m T _ _ _ e h).left
    · exact (faces_sub m l F e h).right

lemma faces_nil (m : ℕ) (l : List (ℕ × ℕ × ℕ)) : faces m l [] = 0 := by cases l <;> rfl

lemma fold_sub {α : Type} (g : α → ℕ) : ∀ (l : List α), ∀ x ∈ l, Sub (g x) (fold Nat.lor g l)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact (Sub.refl _).left
    · exact (fold_sub g l x h).right

lemma often_sub : ∀ (t : Tree), ∀ i ∈ t.leaves, Sub (disc i) (often t)
  | .leaf j, i, h => by simp only [Tree.leaves, List.mem_singleton] at h; exact h ▸ Sub.refl _
  | .node _ a b c, i, h => by
    simp only [Tree.leaves, List.mem_append] at h
    rcases h with h | h | h
    · exact (often_sub a i h).left
    · exact (often_sub b i h).left.right
    · exact (often_sub c i h).right.right

/-! ### No disc twice -/

lemma fold_append {α : Type} {f : ℕ → ℕ → ℕ} (hf : ∀ a b c, f (f a b) c = f a (f b c)) (h0 : ∀ a, f 0 a = a) (g : α → ℕ) (l l' : List α) : fold f g (l ++ l') = f (fold f g l) (fold f g l') := by
  induction l with
  | nil => exact (h0 _).symm
  | cons a l ih => show f (g a) (fold f g (l ++ l')) = f (f (g a) (fold f g l)) _; rw [ih, hf]

lemma once_eq {f : ℕ → ℕ → ℕ} (hf : ∀ a b c, f (f a b) c = f a (f b c)) (h0 : ∀ a, f 0 a = a) : ∀ t : Tree, once f t = fold f disc t.inner
  | .leaf _ => rfl
  | .node i a b c => by
    show f (disc i) (f (once f a) (f (once f b) (once f c))) = f (disc i) (fold f disc (a.inner ++ (b.inner ++ c.inner)))
    rw [fold_append hf h0, fold_append hf h0, once_eq hf h0 a, once_eq hf h0 b, once_eq hf h0 c]

lemma fold_flatMap {f : ℕ → ℕ → ℕ} (hf : ∀ a b c, f (f a b) c = f a (f b c)) (h0 : ∀ a, f 0 a = a) (F : List Tree) : fold f (once f) F = fold f disc (F.flatMap Tree.inner) := by
  induction F with
  | nil => rfl
  | cons t F ih => rw [List.flatMap_cons, fold_append hf h0, ← ih, ← once_eq hf h0]; rfl

lemma or_le_add (a b : ℕ) : a ||| b ≤ a + b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have h1 := ih (a / 2) (by omega) (b / 2)
      have h2 : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.or_div_two
      have h3 : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := Nat.or_mod_two_eq_one
      omega

/-- If the sum of some powers of 2 is their `lor`, no power is there twice. -/
lemma nodup_of_fold {α : Type} (p : α → ℕ) : ∀ l : List α, fold Nat.lor (fun x => 2 ^ p x) l = fold Nat.add (fun x => 2 ^ p x) l → l.Nodup := by
  have hle : ∀ l : List α, fold Nat.lor (fun x => 2 ^ p x) l ≤ fold Nat.add (fun x => 2 ^ p x) l := fun l => by
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact (or_le_add _ _).trans (Nat.add_le_add_left ih _)
  intro l h
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    have h1 : 2 ^ p a ||| fold Nat.lor (fun x => 2 ^ p x) l = 2 ^ p a + fold Nat.add (fun x => 2 ^ p x) l := h
    have h2 := or_le_add (2 ^ p a) (fold Nat.lor (fun x => 2 ^ p x) l)
    have h3 := hle l
    refine List.nodup_cons.2 ⟨fun ha => ?_, ih (by omega)⟩
    have h4 : (fold Nat.lor (fun x => 2 ^ p x) l).testBit (p a) = true := fold_sub (fun x => 2 ^ p x) l a ha _ Nat.testBit_two_pow_self
    have h5 : 2 ^ p a ||| fold Nat.lor (fun x => 2 ^ p x) l = fold Nat.lor (fun x => 2 ^ p x) l := Nat.eq_of_testBit_eq fun q => by
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hq : p a = q
      · rw [← hq, h4]; simp
      · simp [hq]
    have := Nat.two_pow_pos (p a)
    omega

/-! ### The check for the job -/

/-- What the numbers of a job say. -/
structure Good (L : Leaf) (F : List Tree) (m : ℕ) : Prop where
  le : L.k ≤ m
  edge : ∀ e ∈ L.edges, 3 ≤ e.2
  lt : ∀ e ∈ Check.contacts L F, e.1 < m + 3 ∧ e.2 < m
  all : ∀ e ∈ Check.contacts L F, (job L F m).all.testBit (place m e.1 (e.2 + 3)) = true
  /-- The discs of the core have no other contacts. -/
  core : ∀ u < m + 4, ∀ v < L.k + 3, (job L F m).all.testBit (place m u v) = true → (job L F m).core.testBit (place m u v) = true
  often : ∀ i ∈ F.flatMap Tree.leaves, Sub (disc i) (job L F m).often
  once : ∀ i ∈ F.flatMap Tree.inner, Sub (disc i) (job L F m).once
  empty : F = [] → (job L F m).often = 0
  trees : F ≠ [] → F.length = L.faces.length ∧ L.faces.Nodup ∧ (F.flatMap Tree.inner).Nodup

lemma lor_assoc' (a b c : ℕ) : Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := Nat.lor_assoc a b c

/-- A contact whose bits are allowed. -/
lemma contact_ok {u v c : ℕ} (h : Sub (contact m u v) c) (hc : Sub c (allowed m)) : u < m + 3 ∧ IsDisc m v ∧ c.testBit (place m u v) = true := by
  have e : contact m u v = 2 ^ (128 * (u + (m + 4) * v) + 127) ||| (2 ^ (128 * u + 1) ||| 2 ^ (128 * v + 2)) := rfl
  refine ⟨?_, ?_, h _ (by rw [e, Nat.testBit_or, place, Nat.testBit_two_pow_self, Bool.true_or])⟩
  · have := hc _ (h (128 * u + 1) (by rw [e, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_self]; simp))
    rw [allowed_one] at this
    exact of_decide_eq_true this
  · have := hc _ (h (128 * v + 2) (by rw [e, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_self]; simp))
    rw [allowed_two] at this
    exact of_decide_eq_true this

lemma place_mod_eq (m u v k : ℕ) (hu : u < m + 4) (hv : v < k + 3) : place m u v < 128 * (m + 4) * (k + 3) := by
  have h1 : u + (m + 4) * v < (m + 4) * (v + 1) := by rw [Nat.mul_succ]; omega
  have h2 : (m + 4) * (v + 1) ≤ (m + 4) * (k + 3) := Nat.mul_le_mul_left _ (by omega)
  rw [place, Nat.mul_assoc]; omega

theorem fits_sound {L : Leaf} {F : List Tree} (h : fits L F m = true) : Good L F m := by
  set c := Nat.lor (edges m L.edges) (faces m L.faces F) with hc
  have h' : Nat.ble L.k m = true ∧ Nat.beq (c &&& allowed m) c = true ∧ (F ≠ [] → treesOK L F m = true) := by
    unfold fits at h
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1, h.2.1, fun hF => by cases F with | nil => exact absurd rfl hF | cons _ _ => exact h.2.2⟩
  obtain ⟨h1, h2, h3⟩ := h'
  have hall : Sub c (allowed m) := fun p hp => by
    have := congrArg (Nat.testBit · p) (Nat.eq_of_beq_eq_true h2)
    simp only [Nat.testBit_and, hp, Bool.true_and] at this
    exact this
  have hjob : (job L F m).all = c &&& rows m (rep 128 (m + 3) * top) := rfl
  have hcore : (job L F m).core = edges m L.edges &&& rows m (rep 128 (m + 3) * top) := rfl
  have hedge : ∀ e ∈ L.edges, e.1 < m + 3 ∧ IsDisc m e.2 ∧ c.testBit (place m e.1 e.2) = true := fun e he => contact_ok (edges_sub m _ e he).left hall
  have hcon : ∀ e ∈ Check.contacts L F, e.1 < m + 3 ∧ e.2 < m ∧ c.testBit (place m e.1 (e.2 + 3)) = true := fun e he => by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      obtain ⟨a1, a2, a3⟩ := hedge e' he'
      rw [Nat.ble_eq_true_of_le a2.1]
      have a4 := a2.1
      have a5 := a2.2
      refine ⟨a1, ?_, ?_⟩
      · show e'.2 - 3 < m; omega
      · show c.testBit (place m e'.1 (e'.2 - 3 + 3)) = true; rwa [Nat.sub_add_cancel a4]
    · obtain ⟨a1, a2, a3⟩ := contact_ok ((faces_sub m L.faces F e he).right (b := edges m L.edges)) hall
      exact ⟨a1, by have := a2.2; omega, a3⟩
  have hn : ∀ {a u v : ℕ}, u < m + 3 → IsDisc m v → a.testBit (place m u v) = true → (a &&& rows m (rep 128 (m + 3) * top)).testBit (place m u v) = true := fun hu hv ha => by
    rw [Nat.testBit_and, ha, place, testBit_contacts (by omega) (by have := hv.2; omega) (by norm_num)]; simp [hu, hv]
  refine ⟨Nat.le_of_ble_eq_true h1, fun e he => (hedge e he).2.1.1, fun e he => ⟨(hcon e he).1, (hcon e he).2.1⟩, fun e he => ?_, fun u hu v hv ha => ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun hF => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hcon e he
    rw [hjob]; exact hn a1 ⟨by omega, by omega⟩ a3
  · by_cases hF : F = []
    · have : c = edges m L.edges := by rw [hc, hF, faces_nil]; exact Nat.or_zero _
      rw [hcore, ← this, ← hjob]; exact ha
    · have h3 := h3 hF
      simp only [treesOK, Bool.and_eq_true] at h3
      have h4 : (job L F m).all % 2 ^ (128 * (m + 4) * (L.k + 3)) = (job L F m).core := Nat.eq_of_beq_eq_true h3.1
      rw [← h4, Nat.testBit_mod_two_pow, ha, decide_eq_true (place_mod_eq m u v L.k hu hv)]; rfl
  · obtain ⟨t, ht, hi⟩ := List.mem_flatMap.1 hi
    exact fun p hp => fold_sub often F t ht p (often_sub t i hi p hp)
  · have : (job L F m).once = fold Nat.lor disc (F.flatMap Tree.inner) := fold_flatMap lor_assoc' Nat.zero_or F
    rw [this]; exact fold_sub disc _ i hi
  · rintro rfl; rfl
  · have h3 := h3 hF
    simp only [treesOK, Bool.and_eq_true] at h3
    obtain ⟨-, a1, a2, a3⟩ := h3
    refine ⟨Nat.eq_of_beq_eq_true a1, nodup_of_fold _ _ (Nat.eq_of_beq_eq_true a2), nodup_of_fold (fun i => 128 * (i + 3) + 127) _ ?_⟩
    have a3 := Nat.eq_of_beq_eq_true a3
    rw [fold_flatMap lor_assoc' Nat.zero_or, fold_flatMap (f := Nat.add) Nat.add_assoc Nat.zero_add] at a3
    exact a3

/-- The conditions on the core and the trees that `losesIn_of_contacts` needs. -/
lemma Good.fits {L : Leaf} {F : List Tree} (h : Good L F m) {n : ℕ} (hn : n = L.k ∨ F ≠ []) : Check.Fits n L F m where
  edge e he := .inr (h.edge e he)
  lt e he := (h.lt e he).2
  le := h.le
  trees := hn.imp_right fun hF => ⟨(h.trees hF).1, (h.trees hF).2.1⟩

end Packed

end Cores

end Malfatti
