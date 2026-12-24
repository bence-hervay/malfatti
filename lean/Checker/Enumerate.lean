import Checker.Leaf

/-!
# Listing the cores: the computation

Everything that is evaluated to list the cores, without Mathlib. `Complete` proves that no core is missing (`complete_leaves`).

Nodes are numbers: `0, 1, 2` are the outer nodes, `3, 4, …` the discs in the order in which they are found. The space that is not yet cut into faces consists of
polygons with at least four corners. One step takes the first side `a → b` of the first polygon `a, b, …`. The third node of the face on it is

* a new disc `w`: the polygon becomes `a, w, b, …`;
* or another corner `w` of the polygon, which is cut into the face, `w, b, …` and `a, w, …`. A part with two corners is nothing, a part with three corners is a face
  (in a core every triangle is a face).

Every triangle must be a face. So `w` is refused if one of the new edges is there already, or if it closes a triangle that is not one of the new faces. This is
exact: almost every state of the search leads to a core.
-/

namespace Malfatti

namespace Cores

/-- A state of the search. `next` is the first number that is not used yet. The number `adj` has the bit `(k + 3) x + y` if the nodes `x` and `y` are joined;
the edges between outer nodes are there, but not in the list `edges`. -/
structure State where
  next : Nat
  adj : Nat
  edges : List (Nat × Nat)
  faces : List (Nat × Nat × Nat)
  todo : List (List Nat)

namespace Enumerate

/-- The set of the nodes of a list, if there is only one. -/
def single : List Nat → Nat
  | [z] => 2 ^ z
  | _ => 0

/-- The number whose bits `W x + y` and `W y + x` are set. -/
def pair (W x y : Nat) : Nat := (2 ^ (W * x + y)) ||| (2 ^ (W * y + x))

/-- The polygon `x, y, l` may be cut off with the new edge `x - y`: the two nodes are not joined yet, and their common neighbours are the third node of the face on
the other side, in the set `c`, and the third corner of the polygon, if it has three. -/
def fits (W adj x y c : Nat) : List Nat → Bool
  | [] => true
  | z :: l =>
    Nat.beq ((adj >>> (W * x)) &&& 2 ^ y) 0 &&
      Nat.beq ((((adj >>> (W * x)) &&& (adj >>> (W * y))) % 2 ^ W) ||| (c ||| single (z :: l))) (c ||| single (z :: l))

/-- Cuts the polygon `x, y, l` off with the new edge `x - y`. With three corners it is a face. -/
def part (W x y : Nat) (l : List Nat) (s : State) : State :=
  match l with
  | [] => s
  | [z] => ⟨s.next, s.adj ||| pair W x y, (x, y) :: s.edges, (x, y, z) :: s.faces, s.todo⟩
  | z :: t :: l => ⟨s.next, s.adj ||| pair W x y, (x, y) :: s.edges, s.faces, (x :: y :: z :: t :: l) :: s.todo⟩

/-- The states after the choice of a corner `w` in `l` of the polygon `a, b, l₁, l` for the face on `a → b`. -/
def corners (W a b : Nat) (s : State) : List Nat → List Nat → List State
  | _, [] => []
  | l₁, w :: l₂ =>
    bif fits W s.adj a w (2 ^ b) l₂ && fits W s.adj w b (2 ^ a) l₁ then
      part W w b l₁ (part W a w l₂ ⟨s.next, s.adj, s.edges, (a, b, w) :: s.faces, s.todo⟩) :: corners W a b s (l₁ ++ [w]) l₂
    else corners W a b s (l₁ ++ [w]) l₂

/-- The state after the choice of a new disc for the face on the side `a → b` of the polygon `a, b, l`. -/
def insert (W a b : Nat) (l : List Nat) (s : State) : State :=
  ⟨s.next + 1, (s.adj ||| pair W a s.next) ||| pair W b s.next, (a, s.next) :: (b, s.next) :: s.edges, (a, b, s.next) :: s.faces,
    (a :: s.next :: b :: l) :: s.todo⟩

/-- One step of the search. -/
def step (k : Nat) (s : State) : List State :=
  match s.todo with
  | (a :: b :: l) :: todo =>
    let s' : State := ⟨s.next, s.adj, s.edges, s.faces, todo⟩
    bif Nat.blt s.next (k + 3) then insert (k + 3) a b l s' :: corners (k + 3) a b s' [] l else corners (k + 3) a b s' [] l
  | _ => []

/-- The cores that begin with the state `s`, found in less than `f` steps. -/
def run (k : Nat) : Nat → State → List Leaf
  | 0, _ => []
  | f + 1, s =>
    match s.todo with
    | [] => bif Nat.beq s.next (k + 3) then [⟨k, s.edges, s.faces⟩] else []
    | _ :: _ => (step k s).flatMap (run k f)

/-- The states after `d` steps from `s` (or at the end, if it comes earlier). -/
def cut (k : Nat) : Nat → State → List State
  | 0, s => [s]
  | d + 1, s =>
    match s.todo with
    | [] => [s]
    | _ :: _ => (step k s).flatMap (cut k d)

/-- The first face, on the outer edge `0 → 1`, always has a new disc. -/
def start (k : Nat) : State :=
  ⟨4, (((pair (k + 3) 0 1 ||| pair (k + 3) 1 2) ||| pair (k + 3) 2 0) ||| pair (k + 3) 0 3) ||| pair (k + 3) 1 3, [(0, 3), (1, 3)], [(0, 1, 3)], [[0, 3, 1, 2]]⟩

end Enumerate

open Enumerate

/-- All cores with `k` discs, for every order of the outer nodes. -/
def leaves (k : Nat) : List Leaf := run k (2 * k + 1) (start k)

/-- The states after `d` steps of the search. -/
def cuts (k d : Nat) : List State := cut k (min d (2 * k)) (start k)

/-- The cores that begin with a state in `cuts k d`: `leaves k = (cuts k d).flatMap (finish k d)`. -/
def finish (k d : Nat) (s : State) : List Leaf := run k (2 * k + 1 - min d (2 * k)) s

/-! ### Checking all cores

The same search once more, as a Boolean function that asks a question `p` about every core without making the list. For the kernel it is about twice as fast as `(leaves k).all p`: the
state is passed on in five arguments, the next step (`go`) is a function, and the operations are those that the kernel evaluates directly. `Pieces` proves that it gives the
same result. -/

namespace Enumerate

/-- What is done with the next state: a function of `adj`, `edges`, `faces`, `todo`. -/
abbrev Next := Nat → List (Nat × Nat) → List (Nat × Nat × Nat) → List (List Nat) → Bool

/-- `fits`, for the rows `rx` and `ry` of the nodes `x` and `y`. -/
def fitsRows (W rx ry y c : Nat) (l : List Nat) : Bool :=
  match l with
  | [] => true
  | z :: l =>
    (fun c => Nat.beq (Nat.land rx (Nat.pow 2 y)) 0 && Nat.beq (Nat.lor (Nat.mod (Nat.land rx ry) (Nat.pow 2 W)) c) c)
      (match l with | [] => Nat.lor c (Nat.pow 2 z) | _ :: _ => Nat.lor c 0)

/-- `pair`. -/
def pairBits (W x y : Nat) : Nat := Nat.lor (Nat.pow 2 (Nat.add (Nat.mul W x) y)) (Nat.pow 2 (Nat.add (Nat.mul W y) x))

/-- `part`, then `go`. -/
def partThen (W x y : Nat) (l : List Nat) (A : Nat) (E : List (Nat × Nat)) (F : List (Nat × Nat × Nat)) (T : List (List Nat)) (go : Next) : Bool :=
  match l with
  | [] => go A E F T
  | z :: l' =>
    match l' with
    | [] => go (Nat.lor A (pairBits W x y)) ((x, y) :: E) ((x, y, z) :: F) T
    | _ :: _ => go (Nat.lor A (pairBits W x y)) ((x, y) :: E) F ((x :: y :: l) :: T)

/-- `go` holds for all states in `corners`. `ra`, `rb` are the rows of `a` and `b`. -/
def cornersAll (W a b A ra rb : Nat) (E : List (Nat × Nat)) (F : List (Nat × Nat × Nat)) (T : List (List Nat)) (go : Next) : List Nat → List Nat → Bool
  | _, [] => true
  | l₁, w :: l₂ =>
    (fun rw =>
      bif fitsRows W ra rw w (Nat.pow 2 b) l₂ && fitsRows W rw rb b (Nat.pow 2 a) l₁ then
        partThen W a w l₂ A E ((a, b, w) :: F) T fun A E F T => partThen W w b l₁ A E F T go
      else true) (Nat.shiftRight A (Nat.mul W w)) && cornersAll W a b A ra rb E F T go (l₁ ++ [w]) l₂

/-- `p` holds for all cores in `run`. `W` is `k + 3`. -/
def runAll (k W : Nat) (p : Leaf → Bool) : Nat → Nat → Next
  | 0, _, _, _, _, _ => true
  | f + 1, n, A, E, F, T =>
    match T with
    | [] => bif Nat.beq n W then p ⟨k, E, F⟩ else true
    | P :: T =>
      match P with
      | [] => true
      | a :: P =>
        match P with
        | [] => true
        | b :: l =>
          (bif Nat.blt n W then
            runAll k W p f (Nat.succ n) (Nat.lor (Nat.lor A (pairBits W a n)) (pairBits W b n)) ((a, n) :: (b, n) :: E) ((a, b, n) :: F) ((a :: n :: b :: l) :: T)
          else true) && cornersAll W a b A (Nat.shiftRight A (Nat.mul W a)) (Nat.shiftRight A (Nat.mul W b)) E F T (runAll k W p f n) [] l

end Enumerate

/-- `p` holds for all cores in `finish k d s`. -/
def every (k : Nat) (p : Leaf → Bool) (d : Nat) (s : State) : Bool := runAll k (k + 3) p (2 * k + 1 - min d (2 * k)) s.next s.adj s.edges s.faces s.todo

/-- `p` holds for all cores that begin with the states number `a, …, a + m - 1` after `d` steps. -/
def piece (k : Nat) (p : Leaf → Bool) (d a m : Nat) : Bool := (((cuts k d).drop a).take m).all (every k p d)

end Cores

end Malfatti
