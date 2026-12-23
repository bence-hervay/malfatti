import Modules.General.GraphData

/-!
# Listing the triangulations: the computation

Everything that the kernel computes to list the triangulations, without Mathlib (see `GraphData`):

* `search`: runs through all triangulations;
* `compile`: the equations of a triangulation, as a `Graph`;
* `leafOk`: the triangulation is *stacked* (its discs are inserted one after the other in gaps between three touching
  nodes), or in a given list of graphs;
* `piece`: a part of the search, so that the kernel can check one part after the other.

`Search`, `Compile`, `Reduction` and `Pieces` prove that these functions are correct.
-/

namespace Malfatti

namespace Search

/-! ### The search -/

/-- Darts with the third node of the face on their left: `(u, v, w)`. -/
abbrev Faces := List (Nat × Nat × Nat)

/-- The third node on the left of `u → v`, plus one; `0` if the face is not known. -/
def find : Faces → Nat → Nat → Nat
  | [], _, _ => 0
  | t :: th, u, v => bif Nat.beq t.1 u && Nat.beq t.2.1 v then t.2.2 + 1 else find th u v

/-- The outer sides of the three contacts between sides bound no face. -/
def isOut (u v : Nat) : Bool :=
  (Nat.beq u 1 && Nat.beq v 0) || (Nat.beq u 2 && Nat.beq v 1) || (Nat.beq u 0 && Nat.beq v 2)

/-- The dart `u → v` can still get a face. -/
def free (th : Faces) (u v : Nat) : Bool := !isOut u v && Nat.beq (find th u v) 0

/-- Add the face `u`, `v`, `w`. -/
def addFace (th : Faces) (u v w : Nat) : Faces := (u, v, w) :: (v, w, u) :: (w, u, v) :: th

/-- The open darts after adding the face `u`, `v`, `w`. -/
def addTodo (th : Faces) (u v w : Nat) (todo : List (Nat × Nat)) : List (Nat × Nat) :=
  ((w, v) :: (u, w) :: todo).filter fun d => free (addFace th u v w) d.1 d.2

/-- The search. `k` is the number of discs found so far. -/
def search (n : Nat) (leaf : Faces → Bool) : Nat → Nat → Faces → List (Nat × Nat) → Bool
  | 0, _, _, _ => false
  | _ + 1, k, th, [] => Nat.blt k n || leaf th
  | f + 1, k, th, (u, v) :: todo =>
    (List.range (min (k + 4) (n + 3))).all fun w =>
      Nat.beq w u || Nat.beq w v || !free th v w || !free th w u ||
      Nat.blt (6 * n + 3) ((addFace th u v w).length + (addTodo th u v w todo).length) ||
      search n leaf f (bif Nat.beq w (k + 3) then k + 1 else k) (addFace th u v w) (addTodo th u v w todo)

/-- The search from the start: the inner sides of the three contacts between sides are open. -/
def run (n : Nat) (leaf : Faces → Bool) : Bool := search n leaf (3 * n + 4) 0 [] [(0, 1), (1, 2), (2, 0)]

/-! ### The equations of a triangulation -/

/-- Rotate a face so that the smallest name comes first. -/
def rotMin (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  bif Nat.blt t.1 t.2.1 && Nat.blt t.1 t.2.2 then t
  else bif Nat.blt t.2.1 t.1 && Nat.blt t.2.1 t.2.2 then (t.2.1, t.2.2, t.1) else (t.2.2, t.1, t.2.1)

/-- The faces with three discs, each once. -/
def tris (th : Faces) : Faces := th.filter fun t => Nat.ble 3 t.1 && Nat.blt t.1 t.2.1 && Nat.blt t.1 t.2.2

/-- The position of a face in a list. -/
def idx : Faces → Nat × Nat × Nat → Nat
  | [], _ => 0
  | s :: l, t => bif Nat.beq s.1 t.1 && Nat.beq s.2.1 t.2.1 && Nat.beq s.2.2 t.2.2 then 0 else idx l t + 1

/-- The contribution of the face `(v, a, b)` to the equation of the disc `v`: pairs `(y, c)`. -/
def pairsOf (n : Nat) (l : Faces) (t : Nat × Nat × Nat) : List (Nat × Nat) :=
  bif Nat.ble 3 t.2.1 then bif Nat.ble 3 t.2.2 then [(n + idx l (rotMin t), 2)] else [(t.2.1 - 3, 1)]
  else bif Nat.ble 3 t.2.2 then [(t.2.2 - 3, 1)] else []

/-- The corner in the face `(v, a, b)`, if it has two sides. -/
def cornersOf (t : Nat × Nat × Nat) : List Nat :=
  bif Nat.ble 3 t.2.1 || Nat.ble 3 t.2.2 then [] else [3 - t.2.1 - t.2.2]

/-- The faces at the node `v`. -/
def facesAt (th : Faces) (v : Nat) : Faces := th.filter fun t => Nat.beq t.1 v

/-- The nodes of the graph. -/
def compile (n : Nat) (th : Faces) : List (Nat × List (Nat × Nat) × List Nat) :=
  ((List.range n).map fun x =>
    (x, (facesAt th (x + 3)).flatMap (pairsOf n (tris th)), (facesAt th (x + 3)).flatMap cornersOf)) ++
  (List.range (tris th).length).map fun i =>
    (fun t : Nat × Nat × Nat => (n + i, [(t.1 - 3, 2), (t.2.1 - 3, 2), (t.2.2 - 3, 2)], [])) ((tris th).getD i (0, 0, 0))

/-- `p`, `l` are consecutive nodes around side `2`, up to side `1`. -/
def chainFrom (th : Faces) : Nat → List Nat → Bool
  | p, [] => Nat.beq (find th 2 p) 2
  | p, a :: l => Nat.beq (find th 2 p) (a + 4) && chainFrom th (a + 3) l

/-! ### Stacked triangulations -/

/-- The dart from `x` to `d` has a face. -/
def linked (th : Faces) (x d : Nat) : Bool := !Nat.beq (find th x d) 0

/-- The discs found by filling the gap `x`, `y`, `z` with a disc that touches all three, and then the three smaller
gaps. `opp` is the node on the other side of the gap. -/
def fill (n : Nat) (th : Faces) : Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _, _ => []
  | f + 1, x, y, z, opp =>
    match (List.range n).find? fun d =>
      !Nat.beq (d + 3) opp && linked th x (d + 3) && linked th y (d + 3) && linked th z (d + 3) with
    | none => []
    | some d => d :: (fill n th f x y (d + 3) z ++ fill n th f y z (d + 3) x ++ fill n th f z x (d + 3) y)

/-- All discs are found by filling gaps. -/
def stacked (n : Nat) (th : Faces) : Bool :=
  (fun l => (List.range n).all fun d => l.any (Nat.beq d)) (fill n th n 0 1 2 0)

/-- Two lists are equal, entry by entry (cheaper for the kernel than `decide (l = m)`). -/
def sameList {α : Type} (same : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: l, b :: m => same a b && sameList same l m
  | _, _ => false

/-- Two nodes of a graph are equal. -/
def sameNode (a b : Nat × List (Nat × Nat) × List Nat) : Bool :=
  Nat.beq a.1 b.1 && (sameList (fun p q => Nat.beq p.1 q.1 && Nat.beq p.2 q.2) a.2.1 b.2.1 &&
    sameList Nat.beq a.2.2 b.2.2)

/-- The triangulation is stacked or in the list. -/
def leafOk (n : Nat) (graphs : List Graph) (th : Faces) : Bool :=
  stacked n th ||
    (fun c => graphs.any fun G => sameList sameNode G.nodes c && chainFrom th 0 G.chain) (compile n th)

/-! ### Pieces -/

/-- A state of the search: the number of discs found, the darts with a known face, the open darts. -/
abbrev Partial := Nat × Faces × List (Nat × Nat)

/-- The states after `d` steps of `search` (or at the end, if it comes earlier). -/
def cut (n : Nat) : Nat → Nat → Faces → List (Nat × Nat) → List Partial
  | 0, k, th, todo => [(k, th, todo)]
  | _ + 1, k, th, [] => [(k, th, [])]
  | d + 1, k, th, (u, v) :: todo =>
    (List.range (min (k + 4) (n + 3))).flatMap fun w =>
      bif Nat.beq w u || Nat.beq w v || !free th v w || !free th w u ||
        Nat.blt (6 * n + 3) ((addFace th u v w).length + (addTodo th u v w todo).length)
      then [] else cut n d (bif Nat.beq w (k + 3) then k + 1 else k) (addFace th u v w) (addTodo th u v w todo)

/-- The states after `d` steps from the start. -/
def cuts (n d : Nat) : List Partial := cut n d 0 [] [(0, 1), (1, 2), (2, 0)]

/-- The search from the states number `a, …, a + m - 1`. -/
def piece (n d a m : Nat) (graphs : List Graph) : Bool :=
  (((cuts n d).drop a).take m).all fun s => search n (leafOk n graphs) (3 * n + 4 - d) s.1 s.2.1 s.2.2

end Search

end Malfatti
