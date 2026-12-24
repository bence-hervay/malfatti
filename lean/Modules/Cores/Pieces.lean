import Checker.Enumerate
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Nat

/-!
# The list of cores, in pieces

* `leaves_eq_cuts`: `leaves k = (cuts k d).flatMap (finish k d)`, the search may be cut after `d` steps;
* `every_eq`: the fast function `every` asks its question about all cores in `finish`;
* `forall_leaves_of_pieces`: if a check succeeds on all pieces, all cores in `leaves k` pass it. `Checked` does the same for pieces of different sizes.
-/

namespace Malfatti

namespace Cores

namespace Enumerate

lemma run_nil {k f : ℕ} {s : State} (h : s.todo = []) : run k (f + 1) s = bif Nat.beq s.next (k + 3) then [⟨k, s.edges, s.faces⟩] else [] := by
  rw [run, h]

lemma run_cons {k f : ℕ} {s : State} (h : s.todo ≠ []) : run k (f + 1) s = (step k s).flatMap (run k f) := by
  rw [run]; split
  · contradiction
  · rfl

/-- The search, cut after `d` steps. -/
lemma run_eq_cut (k f : ℕ) : ∀ d s, run k (f + 1 + d) s = (cut k d s).flatMap (run k (f + 1))
  | 0, s => by simp [cut]
  | d + 1, s => by
    rw [cut, ← Nat.add_assoc]
    split
    · next h => rw [run_nil h, List.flatMap_singleton, run_nil h]
    · next h => rw [run_cons (by rw [h]; simp), List.flatMap_assoc]; exact List.flatMap_congr fun t _ => run_eq_cut k f d t

/-! ### The fast version -/

lemma fitsRows_eq (W adj x y c : ℕ) (l : List ℕ) : fitsRows W (Nat.shiftRight adj (Nat.mul W x)) (Nat.shiftRight adj (Nat.mul W y)) y c l = fits W adj x y c l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

lemma partThen_eq {W x y : ℕ} {l : List ℕ} {s : State} {go : Next} :
    partThen W x y l s.adj s.edges s.faces s.todo go = (fun t : State => go t.adj t.edges t.faces t.todo) (part W x y l s) := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

lemma part_next_eq (W x y : ℕ) (l : List ℕ) (s : State) : (part W x y l s).next = s.next := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

lemma cornersAll_eq {W a b : ℕ} {s : State} {go : ℕ → Next} (l₁ l : List ℕ) :
    cornersAll W a b s.adj (Nat.shiftRight s.adj (Nat.mul W a)) (Nat.shiftRight s.adj (Nat.mul W b)) s.edges s.faces s.todo (go s.next) l₁ l =
      (corners W a b s l₁ l).all fun t => go t.next t.adj t.edges t.faces t.todo := by
  induction l generalizing l₁ with
  | nil => rfl
  | cons w l ih =>
    rw [cornersAll, corners, ih]
    beta_reduce
    rw [fitsRows_eq, fitsRows_eq]
    change ((bif fits W s.adj a w (2 ^ b) l && fits W s.adj w b (2 ^ a) l₁ then _ else true) && _) = _
    cases fits W s.adj a w (2 ^ b) l && fits W s.adj w b (2 ^ a) l₁
    · rfl
    · rw [Bool.cond_true, Bool.cond_true, List.all_cons, part_next_eq, part_next_eq]
      congr 1
      have h1 := partThen_eq (W := W) (x := a) (y := w) (l := l) (s := ⟨s.next, s.adj, s.edges, (a, b, w) :: s.faces, s.todo⟩)
        (go := fun A E F T => partThen W w b l₁ A E F T (go s.next))
      exact h1.trans partThen_eq

lemma runAll_eq {k : ℕ} {p : Leaf → Bool} (f : ℕ) (s : State) :
    runAll k (k + 3) p f s.next s.adj s.edges s.faces s.todo = (run k f s).all p := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    obtain ⟨n, A, E, F, T⟩ := s
    match T with
    | [] =>
      rw [run_nil rfl]
      simp only [runAll]
      cases Nat.beq n (k + 3) <;> simp
    | [] :: T => rw [run_cons (by simp)]; rfl
    | [_] :: T => rw [run_cons (by simp)]; rfl
    | (a :: b :: l) :: T =>
      rw [run_cons (by simp), List.all_flatMap]
      have h1 := cornersAll_eq (W := k + 3) (a := a) (b := b) (s := ⟨n, A, E, F, T⟩) (go := runAll k (k + 3) p f) [] l
      have h2 : (fun t : State => runAll k (k + 3) p f t.next t.adj t.edges t.faces t.todo) = fun t => (run k f t).all p := funext ih
      rw [h2] at h1
      have h3 := ih (insert (k + 3) a b l ⟨n, A, E, F, T⟩)
      simp only [runAll, step]
      rw [h1]
      cases Nat.blt n (k + 3)
      · rw [Bool.cond_false, Bool.cond_false, Bool.true_and]
      · rw [Bool.cond_true, Bool.cond_true, List.all_cons, ← h3]; rfl

end Enumerate

open Enumerate

/-- The search may be cut after `d` steps. -/
theorem leaves_eq_cuts (k d : ℕ) : leaves k = (cuts k d).flatMap (finish k d) := by
  have h : 2 * k + 1 = 2 * k - min d (2 * k) + 1 + min d (2 * k) := by omega
  have h' : 2 * k + 1 - min d (2 * k) = 2 * k - min d (2 * k) + 1 := by omega
  have : finish k d = run k (2 * k - min d (2 * k) + 1) := by funext s; rw [finish, h']
  rw [this, leaves, h, run_eq_cut, cuts]

theorem every_eq (k : ℕ) (p : Leaf → Bool) (d : ℕ) (s : State) : every k p d s = (finish k d s).all p := runAll_eq _ s

/-- From state number `a` after `d` steps on, all cores have the property `P`. -/
def Checked (P : Leaf → Prop) (k d a : ℕ) : Prop := ∀ s ∈ (cuts k d).drop a, ∀ L ∈ finish k d s, P L

/-- After the last state nothing is left to check. -/
lemma checked_nil {P : Leaf → Prop} {k d a : ℕ} (h : Nat.ble (cuts k d).length a = true) : Checked P k d a := by
  intro s hs
  rw [List.drop_eq_nil_of_le (Nat.le_of_ble_eq_true h)] at hs
  exact absurd hs List.not_mem_nil

/-- One more piece. The check `p` may be different in every piece. -/
lemma checked_cons {P : Leaf → Prop} {p : Leaf → Bool} (hp : ∀ L, p L = true → P L) {k d a m : ℕ} (h : piece k p d a m = true) (hr : Checked P k d (a + m)) :
    Checked P k d a := by
  intro s hs L hL
  rw [← List.take_append_drop m ((cuts k d).drop a), List.drop_drop, List.mem_append] at hs
  rcases hs with hs | hs
  · have := List.all_eq_true.1 h s hs
    rw [every_eq] at this
    exact hp L (List.all_eq_true.1 this L hL)
  · exact hr s hs L hL

theorem forall_leaves {P : Leaf → Prop} {k d : ℕ} (h : Checked P k d 0) : ∀ L ∈ leaves k, P L := by
  intro L hL
  rw [leaves_eq_cuts k d, List.mem_flatMap] at hL
  obtain ⟨s, hs, hL⟩ := hL
  exact h s (by rwa [List.drop_zero]) L hL

/-- All pieces of the same size `m`. -/
theorem forall_leaves_of_pieces {P : Leaf → Prop} {p : Leaf → Bool} (hp : ∀ L, p L = true → P L) {k d m N : ℕ} (hN : Nat.ble (cuts k d).length (N * m) = true)
    (h : ∀ i < N, piece k p d (i * m) m = true) : ∀ L ∈ leaves k, P L := by
  have key : ∀ j ≤ N, Checked P k d ((N - j) * m) := by
    intro j
    induction j with
    | zero => exact fun _ => checked_nil hN
    | succ j ih =>
      intro hj
      refine checked_cons hp (h (N - (j + 1)) (by omega)) ?_
      have : (N - (j + 1)) * m + m = (N - j) * m := by rw [← Nat.succ_mul]; congr 1; omega
      rw [this]; exact ih (by omega)
  have := key N le_rfl
  rw [Nat.sub_self, Nat.zero_mul] at this
  exact forall_leaves this

/-- Without pieces. -/
theorem forall_leaves_of_every {P : Leaf → Prop} {p : Leaf → Bool} (hp : ∀ L, p L = true → P L) {k : ℕ} (h : every k p 0 (start k) = true) : ∀ L ∈ leaves k, P L := by
  intro L hL
  rw [every_eq] at h
  exact hp L (List.all_eq_true.1 h L hL)

/-! ### The numbers of cores -/

example : (leaves 3).length = 1 := by decide +kernel
example : (leaves 4).length = 3 := by decide +kernel
example : (leaves 5).length = 12 := by decide +kernel
example : (leaves 6).length = 52 := by decide +kernel

end Cores

end Malfatti
