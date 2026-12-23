import Modules.General.GraphData
import Modules.General.TableData

/-!
# The certificate checker

`check G n tree` proves that packings with contact graph `G` lose against `n` explicit discs of the Apollonian gasket,
for all triangles with `φ 0 ≥ φ 1 ≥ φ 2` (soundness: `CheckerSound.lean`). The triangle of shapes is cut into cells by
the bisection `tree`. In a cell a label is a function that is linear in the angles `φ`, given by its values at the three
vertices, and the certificate contains

* labels `sup` that make every angle sum, except at the node `v0`, less than `π`. By the maximum principle the true
  labels are not larger, if this holds at `v0`;
* for `v0`: either `sup ≥ 0` there (radii are at most `1`), or labels `sub` that make the angle sums larger than `π` on
  the nodes that are not in `mask`, and are too small for the length of side `2`. By the maximum principle
  the true label of `v0` is at most `sub`;
* the names of `n` gasket discs whose area is larger than `∑ exp (4 sup)`.

Everything is computed with natural numbers:

* labels are multiples of `2 ^ -16`, stored with 19 bits as `label + 7 · 2 ^ 16`;
* angles are multiples of `π / W` with `W = 24 · 2 ^ 20`; the angle table gives `512 · W / π · arctan (exp z)`;
* the exponential table gives `512 · 2 ^ 24 · exp y`.

The functions are written with `List.rec` and `Nat.add`, …, because the kernel evaluates them. Nothing is compiled, hence
`noncomputable`.
-/

noncomputable section

namespace Malfatti.Cert

/-! ### Lists -/

/-- `∑ x ∈ l, f x`. -/
def sumOf {α : Type} (f : α → Nat) (l : List α) : Nat := List.rec 0 (fun a _ ih => Nat.add (f a) ih) l

/-- `∀ x ∈ l, f x`. -/
def allOf {α : Type} (f : α → Bool) (l : List α) : Bool := List.rec true (fun a _ ih => and (f a) ih) l

/-- `f 0 ∧ f 1 ∧ f 2`. -/
def all3 (f : Nat → Bool) : Bool := and (f 0) (and (f 1) (f 2))

/-- Twice the difference between the largest and the smallest of three numbers. -/
def spread (a b c : Nat) : Nat :=
  Nat.add (Nat.add (Nat.sub a b) (Nat.sub b a)) (Nat.add (Nat.add (Nat.sub b c) (Nat.sub c b))
    (Nat.add (Nat.sub a c) (Nat.sub c a)))

/-- The largest of three numbers. -/
def max3 (a b c : Nat) : Nat := Nat.add a (Nat.add (Nat.sub b a) (Nat.sub c (Nat.add a (Nat.sub b a))))

/-! ### Tables -/

/-- `512 · W / π · arctan (exp (z / 2 ^ 16 - 16))`, up to `512 · 17`. -/
def atab (z : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.mod (Nat.shiftRight ATAB (Nat.mul 24 (Nat.div z 512))) 16777216) (Nat.sub 512 (Nat.mod z 512)))
    (Nat.mul (Nat.mod (Nat.shiftRight ATAB (Nat.mul 24 (Nat.succ (Nat.div z 512)))) 16777216) (Nat.mod z 512))

/-- `512 · 2 ^ 24 · exp (y / 2 ^ 16 - 28)`, approximately. -/
def etab (y : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.mod (Nat.shiftRight ETAB (Nat.mul 32 (Nat.div y 512))) 4294967296) (Nat.sub 512 (Nat.mod y 512)))
    (Nat.mul (Nat.mod (Nat.shiftRight ETAB (Nat.mul 32 (Nat.succ (Nat.div y 512)))) 4294967296) (Nat.mod y 512))

/-- Upper and lower bound of `512 · 2 ^ 24 · exp (y / 2 ^ 16 - 28)`. -/
def expU (y : Nat) : Nat := Nat.add (etab y) 512
def expL (y : Nat) : Nat := Nat.sub (etab y) (Nat.add (Nat.div (etab y) 65536) 1024)

/-- Bound for the difference between `exp` and its linear interpolation between three points `y₀, y₁, y₂`. -/
def expErr (y : Nat → Nat) : Nat :=
  Nat.succ (Nat.div (Nat.mul (max3 (expU (y 0)) (expU (y 1)) (expU (y 2)))
    (Nat.pow (spread (y 0) (y 1) (y 2)) 2)) 137438953472)

/-! ### Labels -/

/-- Field `i` of 19 bits. -/
def field (B i : Nat) : Nat := Nat.mod (Nat.shiftRight B (Nat.mul 19 i)) 524288

/-- The label of the node `x` at the vertex `k` of the cell. -/
def lab (B x k : Nat) : Nat := field B (Nat.add (Nat.mul 3 x) k)

/-- `c (label y - label x)` at the vertex `k`, for `p = (y, c)`. -/
def diff (B x : Nat) (p : Nat × Nat) (k : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul p.2 (lab B p.1 k)) 1048576) (Nat.mul p.2 (lab B x k))

/-- Error of one summand: table and linear interpolation. The second part is to be divided by `68628`. -/
def spreadSq (B x : Nat) (p : Nat × Nat) : Nat := Nat.pow (spread (diff B x p 0) (diff B x p 1) (diff B x p 2)) 2

/-- Sum of the angles at the node, in units `π / (512 W)`. `q X` is the angle `φ_X`. -/
def angles (q : Nat → Nat) (B k : Nat) (nd : Nat × List (Nat × Nat) × List Nat) : Nat :=
  Nat.add (sumOf (fun p => atab (diff B nd.1 p k)) nd.2.1) (Nat.mul 1024 (sumOf q nd.2.2))

/-- Error bound for this sum. -/
def anglesErr (B : Nat) (nd : Nat × List (Nat × Nat) × List Nat) : Nat :=
  Nat.mul 512 (Nat.add (sumOf (fun _ => 17) nd.2.1) (Nat.succ (Nat.div (sumOf (spreadSq B nd.1) nd.2.1) 68628)))

/-- The angle sum at the node is less than `π` in the whole cell. -/
def nodeSup (q : Nat → Nat → Nat) (B : Nat) (nd : Nat × List (Nat × Nat) × List Nat) : Bool :=
  all3 fun k => Nat.blt (Nat.add (angles (q k) B k nd) (anglesErr B nd)) 12884901888

/-- The angle sum at the node is greater than `π` in the whole cell. -/
def nodeSub (q : Nat → Nat → Nat) (B : Nat) (nd : Nat × List (Nat × Nat) × List Nat) : Bool :=
  all3 fun k => Nat.blt (Nat.add 12884901888 (anglesErr B nd)) (angles (q k) B k nd)

/-- The node `x` is in the set `mask`. -/
def absent (mask x : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight mask x) 2) 1

/-- Remove the neighbours in `mask`. -/
def present (mask : Nat) (nd : Nat × List (Nat × Nat) × List Nat) : Nat × List (Nat × Nat) × List Nat :=
  (nd.1, nd.2.1.filter fun p => !absent mask p.1, nd.2.2)

/-! ### Logarithms at the corners -/

/-- `lam` contains numbers `λ` with `λ - 3 ≤ - 2 ^ 16 · log (tan φ_X) ≤ λ`. The upper bound is correct. -/
def lamHi (q : Nat → Nat → Nat) (lam X k : Nat) : Bool :=
  Nat.ble (Nat.add (atab (Nat.sub 1048576 (lab lam X k))) 8704) (Nat.mul 512 (q k X))

/-- The lower bound `λ - 3` is correct, and in the range of the exponential table. -/
def lamLo (q : Nat → Nat → Nat) (lam X k : Nat) : Bool :=
  and (Nat.ble (lab lam X k) 262143) (or (Nat.ble (lab lam X k) 3)
    (Nat.ble (Nat.add (Nat.mul 512 (q k X)) 8704) (atab (Nat.sub 1048576 (Nat.sub (lab lam X k) 3)))))

/-- `g` contains upper bounds of `2 ^ 16 · log (1 + tan φ_X)`. -/
def gOk (lam g X k : Nat) : Bool :=
  and (Nat.ble (lab g X k) 262143) (Nat.ble (Nat.add 8589934592 (expU (Nat.sub 1835008 (Nat.sub (lab lam X k) 3))))
    (expL (Nat.add 1835008 (lab g X k))))

/-! ### Area -/

/-- The gasket disc number `c`: the incircle, or a disc in corner `(c - 1) % 3`: a chain disc or a side disc. -/
def codeCorner (c : Nat) : Nat := Nat.mod (Nat.sub c 1) 3
def codeKind (c : Nat) : Nat := Nat.mod (Nat.div (Nat.sub c 1) 3) 3
def codeStep (c : Nat) : Nat := Nat.succ (Nat.div (Nat.sub c 1) 9)

/-- Upper bound of `- 2 ^ 16 · log √radius` for the disc number `c`. -/
def codeLog (lam g c k : Nat) : Nat :=
  Nat.rec 0 (fun _ _ => Nat.add (Nat.mul (codeStep c) (lab lam (codeCorner c) k))
    (Nat.rec 0 (fun _ _ => lab g (codeCorner c) k) (codeKind c))) c

/-- The bounds used for the disc number `c` are correct and in the range of the table. -/
def codeOk (q : Nat → Nat → Nat) (lam g c : Nat) : Bool :=
  Nat.rec true (fun _ _ => all3 fun k => and (Nat.ble (codeLog lam g c k) 458752)
    (and (lamHi q lam (codeCorner c) k)
      (Nat.rec true (fun _ _ => and (lamLo q lam (codeCorner c) k) (gOk lam g (codeCorner c) k)) (codeKind c)))) c

/-- `exp (4 log √radius)` for the disc number `c`. -/
def codeExp (lam g c k : Nat) : Nat := Nat.sub 1835008 (Nat.mul 4 (codeLog lam g c k))

/-- `∑ exp (4 sup)` is less than the area of the discs with numbers `codes`. -/
def areaOk (n sup lam g : Nat) (codes : List Nat) : Bool :=
  all3 fun k => Nat.blt
    (Nat.add (sumOf (fun v => expU (Nat.mul 4 (lab sup v k))) (List.range n)) (sumOf (fun c => expErr (codeExp lam g c)) codes))
    (sumOf (fun c => expL (codeExp lam g c k)) codes)

/-- The numbers are strictly decreasing, so the discs are different. -/
def decreasing : List Nat → Bool
  | [] => true
  | a :: l => and (Nat.rec true (fun _ _ => Nat.blt (l.headD 0) a) l.length) (decreasing l)

/-! ### Length of side 2 -/

/-- `(1 - r) tan 2φ_X ≤ d` for the disc `v` in corner `X`, where `log √r ≥ sub`: this follows from
`exp (2 sub) + d · sinh λ ≥ 1`, because `1 / tan 2φ = sinh λ`. -/
def cornerOk (q : Nat → Nat → Nat) (lam sub v X : Nat) (d : Nat → Nat) : Bool :=
  (fun (y t : Nat → Nat) =>
    (fun err => all3 fun k => and (lamLo q lam X k)
      (Nat.ble (Nat.add 288230376151711744 err) (Nat.add (Nat.mul 33554432 (expL (y k))) (Nat.mul (d k) (t k)))))
    (Nat.add (Nat.mul 33554432 (expErr y))
      (Nat.add 2 (Nat.add
        (Nat.div (Nat.mul (max3 (d 0) (d 1) (d 2)) (Nat.pow (spread (q 0 X) (q 1 X) (q 2 X)) 2)) 7372)
        (Nat.div (Nat.mul (spread (d 0) (d 1) (d 2)) (spread (t 0) (t 1) (t 2))) 16)))))
  (fun k => Nat.add (Nat.mul 2 (lab sub v k)) 917504)
  (fun k => Nat.sub (expL (Nat.add 1835008 (Nat.sub (lab lam X k) 3)))
    (expU (Nat.sub 1835008 (Nat.sub (lab lam X k) 3))))

/-- Consecutive pairs of a chain without the nodes in `mask`. -/
def pairs (mask : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | a :: l => match l with
    | [] => []
    | b :: _ => bif or (absent mask a) (absent mask b) then pairs mask l else (a, b) :: pairs mask l

/-- `sub (a) + sub (b)` for the table of `exp`. -/
def pairExp (sub : Nat) (p : Nat × Nat) (k : Nat) : Nat := Nat.add (Nat.add (lab sub p.1 k) (lab sub p.2 k)) 917504

/-- The length of side `2` is larger than possible for radii larger than `sub`. -/
def lengthOk (q : Nat → Nat → Nat) (chain : List Nat) (lam mask sub : Nat) (d : Nat) : Bool :=
  (fun (B A : Nat) (ps : List (Nat × Nat)) (dA dB : Nat → Nat) =>
    and (!absent mask A) (and (!absent mask B) (and (cornerOk q lam sub A 0 dA) (and (cornerOk q lam sub B 1 dB)
      (all3 fun k => Nat.ble
        (Nat.add (Nat.mul 256 (Nat.add (dA k) (dB k))) (sumOf (fun p => expErr (pairExp sub p)) ps))
        (sumOf (fun p => expL (pairExp sub p k)) ps))))))
  (chain.headD 0) (chain.getLastD 0) (pairs mask chain)
  (fun k => Nat.mod (Nat.shiftRight d (Nat.mul 32 k)) 4294967296)
  (fun k => Nat.mod (Nat.shiftRight d (Nat.mul 32 (Nat.add 3 k))) 4294967296)

/-! ### Cells -/

/-- The data for one cell. -/
structure Cell where
  /-- The node at which `sup` is compared with the true label. -/
  v0 : Nat
  /-- Labels with angle sums less than `π`. -/
  sup : Nat
  /-- Bounds for `- log (tan φ)` and `log (1 + tan φ)` at the three corners. -/
  lam : Nat
  g : Nat
  /-- Numbers of `n` gasket discs. -/
  codes : List Nat
  /-- `none` if `sup ≥ 0` at `v0`; otherwise `(mask, sub, d)`. -/
  sub : Option (Nat × Nat × Nat)

/-- The check for one cell. `q k X` is the angle `φ_X` at the vertex `k`. -/
def cellOk (G : Graph) (n : Nat) (q : Nat → Nat → Nat) (c : Cell) : Bool :=
  and (allOf (fun nd => or (Nat.beq nd.1 c.v0) (nodeSup q c.sup nd)) G.nodes)
  (and (match c.sub with
    | none => and (Nat.blt c.v0 n) (all3 fun k => Nat.ble 458752 (lab c.sup c.v0 k))
    | some (mask, sub, d) =>
      and (!absent mask c.v0) (and (all3 fun k => Nat.ble (lab sub c.v0 k) (lab c.sup c.v0 k))
        (and (allOf (fun nd => or (Nat.beq nd.1 c.v0) (or (absent mask nd.1) (nodeSub q sub (present mask nd)))) G.nodes)
          (lengthOk q G.chain c.lam mask sub d))))
  (and (Nat.beq c.codes.length n) (and (decreasing c.codes)
  (and (allOf (codeOk q c.lam c.g) c.codes) (areaOk n c.sup c.lam c.g c.codes)))))

/-- Certificate: bisection of the triangle of shapes, with the data of the cells. `split e l r` cuts the edge opposite to
the vertex `e`. -/
inductive Tree
  | leaf (c : Cell)
  | split (e : Nat) (l r : Tree)

/-- A shape: the numbers `W / π · φ_X`. -/
abbrev Shape := Nat × Nat × Nat

/-- The angle at corner `X`. -/
def Shape.at (s : Shape) (X : Nat) : Nat := Nat.rec s.1 (fun m _ => Nat.rec s.2.1 (fun _ _ => s.2.2) m) X

/-- One of three. -/
def pick {α : Type} (a b c : α) (k : Nat) : α := Nat.rec a (fun m _ => Nat.rec b (fun _ _ => c) m) k

/-- The midpoint. -/
def mid (a b : Shape) : Shape :=
  (Nat.div (Nat.add a.1 b.1) 2, Nat.div (Nat.add a.2.1 b.2.1) 2, Nat.div (Nat.add a.2.2 b.2.2) 2)

/-- The midpoint is exact. -/
def midOk (a b : Shape) : Bool :=
  and (Nat.beq (Nat.mod (Nat.add a.1 b.1) 2) 0) (and (Nat.beq (Nat.mod (Nat.add a.2.1 b.2.1) 2) 0)
    (Nat.beq (Nat.mod (Nat.add a.2.2 b.2.2) 2) 0))

/-- The check for a triangle of shapes with vertices `a`, `b`, `c`. -/
def treeOk (G : Graph) (n : Nat) : Tree → Shape → Shape → Shape → Bool
  | .leaf cell, a, b, c => cellOk G n (fun k X => (pick a b c k).at X) cell
  | .split 0 l r, a, b, c => and (midOk b c) (and (treeOk G n l a b (mid b c)) (treeOk G n r a (mid b c) c))
  | .split 1 l r, a, b, c => and (midOk a c) (and (treeOk G n l a b (mid a c)) (treeOk G n r (mid a c) b c))
  | .split _ l r, a, b, c => and (midOk a b) (and (treeOk G n l a (mid a b) c) (treeOk G n r (mid a b) b c))

/-- The graph is well formed: node number `x` stands at position `x`, all numbers are in range. -/
def graphOk (G : Graph) (n : Nat) : Bool :=
  and (decide (G.nodes.map Prod.fst = List.range G.nodes.length)) (and (Nat.ble n G.nodes.length)
    (and (allOf (fun nd => and (allOf (fun p => and (Nat.blt p.1 G.nodes.length) (Nat.ble p.2 2)) nd.2.1)
      (allOf (fun X => Nat.blt X 3) nd.2.2)) G.nodes)
    (and (allOf (fun v => Nat.blt v n) G.chain) (Nat.blt 0 G.chain.length))))

/-- **The checker.** The shapes with `φ 0 ≥ φ 1 ≥ φ 2` form the triangle with the vertices `(4, 4, 4)`, `(6, 6, 0)`,
`(6, 3, 3)`, in units `π / 24`. -/
def check (G : Graph) (n : Nat) (t : Tree) : Bool :=
  and (graphOk G n) (treeOk G n t (4194304, 4194304, 4194304) (6291456, 6291456, 0) (6291456, 3145728, 3145728))

end Malfatti.Cert

end
