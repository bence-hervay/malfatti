import Checker.Check
import Checker.Enumerate

/-!
# Proposals

Floating point: positions and radii of the discs of a core for a given shape (Newton's method for the angles around the discs), discs for its faces, and the gasket discs that greedy is compared with. Nothing here has to be right,
`Check` checks everything that is used.
-/

namespace Malfatti

namespace Cores

namespace Propose

open Check

/-! Constants with a name are computed once. A decimal number in the code would be computed again every time it is used. -/

@[noinline] def pi : Float := 3.141592653589793
@[noinline] def zero : Float := 0.0
@[noinline] def one : Float := 1.0
@[noinline] def two : Float := 2.0
@[noinline] def oneHalf : Float := 0.5
@[noinline] def oneAndHalf : Float := 1.5
@[noinline] def huge : Float := 1e9
@[noinline] def rough : Float := 1e-3
@[noinline] def tinyRadius : Float := 1e-8
@[noinline] def tinyRatio : Float := 1e-10
@[noinline] def unit : Float := 1048576.0
@[noinline] def perUnit : Float := 1.0 / 1048576.0
@[noinline] def shiftX : Float := 64.0
@[noinline] def shiftY : Float := 4.0
@[noinline] def perParam : Float := 1.0 / 65536.0
@[noinline] def fine : Float := 1e-6

/-- A line or circle: a disc with centre `(x, y)` and radius `r` touches it if `k (x² + y² - r²) - 2 (wx x + wy y) + b - 2 r = 0`. -/
structure Node where
  k : Float
  wx : Float
  wy : Float
  b : Float
  deriving Inhabited

@[inline] def Node.disc (x y r : Float) : Node := let k := one / r; ⟨k, k * x, k * y, k * (x * x + y * y) - r⟩

inductive Start
  /-- the disc between the nodes 1 and 2 has its centre at `p + r d` -/
  | corner (px py dx dy : Float)
  /-- the outer node is a disc -/
  | outer (node : Nat) (x y r : Float)
  deriving Inhabited

def Start.id : Start → Nat
  | .corner .. => 0
  | .outer i .. => i + 1

/-- The outer nodes for a shape. `angle i`: half the angle between the contact points of a disc in the corner between the two other sides, negative if there is no such corner. -/
structure Outer where
  n0 : Node
  n1 : Node
  n2 : Node
  a0 : Float
  a1 : Float
  a2 : Float
  start : Start
  free : Bool
  deriving Inhabited

@[inline] def Outer.node (o : Outer) : Nat → Node
  | 0 => o.n0
  | 1 => o.n1
  | _ => o.n2

@[inline] def Outer.angle (o : Outer) : Nat → Float
  | 0 => o.a0
  | 1 => o.a1
  | _ => o.a2

def fl (x : Nat) : Float := x.toFloat * perParam

def outer (K : Kind) (a : Param) : Outer :=
  let p := fl a.p
  let q := fl a.q
  let right : Node := ⟨0, 2.0 * q / (1.0 + q * q), (1.0 - q * q) / (1.0 + q * q), 4.0 / (1.0 + q * q)⟩
  let left : Node := ⟨0, -2.0 * p / (1.0 + p * p), (1.0 - p * p) / (1.0 + p * p), 4.0 / (1.0 + p * p)⟩
  let px := (q - p) / (1.0 - p * q)
  let py := 2.0 / (1.0 - p * q)
  let top := Start.corner px py (-px) (1.0 - py)
  match K with
  | .triangle => ⟨⟨0, 0, -1, 0⟩, right, left, p.atan + q.atan, pi / 2 - p.atan, pi / 2 - q.atan, top, true⟩
  | .corner =>
    let κ := p * p
    ⟨⟨κ, 0, -1, 0⟩, right, left, p.atan + q.atan, -1, -1, if p > 0.6 then .outer 0 0 (-1.0 / κ) (1.0 / κ) else top, a.p == 0⟩
  | .gap =>
    ⟨⟨p, 0, -1, 0⟩, .disc 0 1 1, ⟨(q * q - p) / (1.0 + p), -2.0 * q / (1.0 + p), (1.0 - p) / (1.0 + p), 4.0 / (1.0 + p)⟩, -1, -1, -1, .outer 1 0 1 1, false⟩

/-- An order in which the discs can be placed: new, from, to, left. From the corner at the top the node `0` is not used, because the scale is not known before the end. -/
structure Step where
  new : Nat
  src : Nat
  to : Nat
  left : Bool
  deriving Inhabited

abbrev Faces := Array (Nat × Nat × Nat)

def flat (l : List (Nat × Nat × Nat)) : ByteArray := l.foldl (fun b t => ((b.push t.1.toUInt8).push t.2.1.toUInt8).push t.2.2.toUInt8) .empty

/-- the disc in the corner between the nodes 1 and 2 -/
def topDisc (faces : Faces) : Nat := Id.run do
  for (a, b, c) in faces do
    let has := fun x => a == x || b == x || c == x
    if has 1 && has 2 then return a + b + c - 3
  return 3

def order (k : Nat) (faces : Faces) (start : Start) : Array Step := Id.run do
  let mut placed := Array.replicate (k + 3) false
  let mut avoid := false
  match start with
  | .corner .. => placed := placed.set! (topDisc faces) true; avoid := true
  | .outer i .. => placed := placed.set! i true
  let mut out := #[]
  for _ in [0:k + 1] do
    let mut any := false
    for (a, b, c) in faces do
      for (x, y, z) in [(a, b, c), (b, c, a), (c, a, b)] do
        if avoid && (x == 0 || y == 0) then continue
        if z < 3 || placed[z]! || !(x < 3 || placed[x]!) || !(y < 3 || placed[y]!) then continue
        if placed[x]! then out := out.push ⟨z - 3, x, y, true⟩
        else if placed[y]! then out := out.push ⟨z - 3, y, x, false⟩
        else continue
        placed := placed.set! z true
        any := true
    if !any then break
  return out

/-! Newton's method. The matrix is symmetric, only the part `j ≤ i` is used, entry `(i, j)` at `i k + j`. All loops are functions with the arrays as arguments, which the compiler turns into loops without allocations. -/

@[inline] def addAt (a : FloatArray) (i : Nat) (x : Float) : FloatArray := a.set! i (a.get! i + x)

/-- `s - ∑ m (p, j) m (q, j)` for two rows that begin at `p` and `q` -/
def dotRows (m : FloatArray) : Nat → Nat → Nat → Float → Float
  | 0, _, _, s => s
  | f + 1, p, q, s => dotRows m f (p + 1) (q + 1) (s - m.get! p * m.get! q)

/-- The entries of row `i` (from `ri` on) of the Cholesky factor, for the columns `j < i`; `f` columns are left. -/
def cholRow (k ri : Nat) : Nat → Nat → FloatArray → FloatArray
  | 0, _, m => m
  | f + 1, j, m => cholRow k ri f (j + 1) (m.set! (ri + j) (dotRows m j ri (j * k) (m.get! (ri + j)) * m.get! (j * k + j)))

/-- The Cholesky factor with the inverses of the diagonal, and the solution `y` of the first half. Empty if the matrix is not positive. -/
def chol (k : Nat) : Nat → Nat → FloatArray → FloatArray → FloatArray × FloatArray
  | 0, _, m, y => (m, y)
  | f + 1, i, m, y =>
    let ri := i * k
    let m := cholRow k ri i 0 m
    let s := dotRows m i ri ri (m.get! (ri + i))
    if s > zero then
      let d := one / s.sqrt
      let y := y.set! i (forward m y i ri 0 (y.get! i) * d)
      chol k f (i + 1) (m.set! (ri + i) d) y
    else (.empty, .empty)
where
  forward (m y : FloatArray) : Nat → Nat → Nat → Float → Float
    | 0, _, _, s => s
    | f + 1, p, q, s => forward m y f (p + 1) (q + 1) (s - m.get! p * y.get! q)

/-- The second half: `f` unknowns are left. -/
def back (k : Nat) (m : FloatArray) : Nat → FloatArray → FloatArray
  | 0, y => y
  | i + 1, y =>
    let x := y.get! i * m.get! (i * k + i)
    back k m i (down m x i (i * k) 0 (y.set! i x))
where
  down (m : FloatArray) (x : Float) : Nat → Nat → Nat → FloatArray → FloatArray
    | 0, _, _, y => y
    | f + 1, p, q, y => down m x f (p + 1) (q + 1) (y.set! q (y.get! q - m.get! p * x))

/-- Solves `m d = r`; empty if `m` is not positive. -/
def solve (m r : FloatArray) (k : Nat) : FloatArray :=
  let (m, y) := chol k k 0 m r
  if m.size == 0 then .empty else back k m k y

/-- An edge between the discs `x` and `y` (nodes) with the weight `w`. -/
@[inline] def addEdge (k x y : Nat) (w : Float) (m : FloatArray) : FloatArray :=
  if x > 2 then
    let i := x - 3
    let m := addAt m (i * k + i) w
    if y > 2 then
      let j := y - 3
      let m := addAt m (j * k + j) w
      addAt m (if i > j then i * k + j else j * k + i) (-w)
    else m
  else if y > 2 then let j := y - 3; addAt m (j * k + j) w
  else m

/-- The sum of half the angles at every disc and its derivative, for `f` faces from place `p` on. -/
def assemble (k : Nat) (faces : ByteArray) (o : Outer) (c : FloatArray) : Nat → Nat → FloatArray → FloatArray → FloatArray × FloatArray
  | 0, _, r, m => (r, m)
  | f + 1, p, r, m =>
    let x := (faces.get! p).toNat
    let y := (faces.get! (p + 1)).toNat
    let z := (faces.get! (p + 2)).toNat
    let v := Nat.max x (Nat.max y z)
    let rest := x + y + z - v
    let a := if rest < 4 && x + y + z ≥ 3 + rest && twoSides x y z then o.angle (3 - rest) else (-one)
    if a ≥ zero then assemble k faces o c f (p + 3) (addAt r (v - 3) a) m else
    let e0 := c.get! x
    let e1 := c.get! y
    let e2 := c.get! z
    let ρ := one / (e0 * e1 + e1 * e2 + e2 * e0).sqrt
    let r := if x > 2 then addAt r (x - 3) (e0 * ρ).atan else r
    let r := if y > 2 then addAt r (y - 3) (e1 * ρ).atan else r
    let r := if z > 2 then addAt r (z - 3) (e2 * ρ).atan else r
    let h := oneHalf * ρ
    let w := h * e0 * e1 / (e0 + e1)
    let m := if w > zero then addEdge k x y w m else m
    let w := h * e1 * e2 / (e1 + e2)
    let m := if w > zero then addEdge k y z w m else m
    let w := h * e2 * e0 / (e2 + e0)
    let m := if w > zero then addEdge k z x w m else m
    assemble k faces o c f (p + 3) r m
where
  /-- two of the nodes are outer nodes -/
  twoSides (x y z : Nat) : Bool := (x < 3 && y < 3) || (y < 3 && z < 3) || (z < 3 && x < 3)

def curvatures (l : FloatArray) : Nat → Nat → FloatArray → FloatArray
  | 0, _, c => c
  | f + 1, i, c => curvatures l f (i + 1) (c.set! (i + 3) (Float.exp (-(l.get! i))))

def largestAbs (d : FloatArray) : Nat → Nat → Float → Float
  | 0, _, b => b
  | f + 1, i, b => let x := (d.get! i).abs; largestAbs d f (i + 1) (if x > b then x else b)

def addTimes (d : FloatArray) (s : Float) : Nat → Nat → FloatArray → FloatArray
  | 0, _, l => l
  | f + 1, i, l => addTimes d s f (i + 1) (addAt l i (s * d.get! i))

def newton (k : Nat) (faces : ByteArray) (o : Outer) (tol : Float) (r₀ m₀ : FloatArray) : Nat → FloatArray → FloatArray → FloatArray
  | 0, _, _ => .empty
  | f + 1, c, l =>
    let c := curvatures l k 0 c
    let (r, m) := assemble k faces o c (faces.size / 3) 0 r₀ m₀
    -- the size of a free region is not fixed: disc 0 keeps its size
    let (r, m) := if o.free then (r.set! 0 zero, pin k k 0 m) else (r, m)
    let d := solve m r k
    if d.size == 0 then .empty else
    let big := largestAbs d k 0 zero
    if big < huge then
      let l := addTimes d (if big > oneAndHalf then oneAndHalf / big else one) k 0 l
      if big < tol then l else newton k faces o tol r₀ m₀ f c l
    else .empty
where
  /-- row and column 0 of the unit matrix -/
  pin (k : Nat) : Nat → Nat → FloatArray → FloatArray
    | 0, _, m => m
    | f + 1, i, m => pin k f (i + 1) (m.set! (i * k) (if i == 0 then one else zero))

/-- Logarithms of the radii (up to a common factor if the region is `free`): half the angles at every disc add up to `π`. Empty if it does not converge. -/
def radii (k : Nat) (faces : ByteArray) (o : Outer) (start : FloatArray) (tol : Float) : FloatArray :=
  let c := (((FloatArray.mk (Array.replicate (k + 3) zero)).set! 0 o.n0.k).set! 1 o.n1.k).set! 2 o.n2.k
  newton k faces o tol (.mk (Array.replicate k (-pi))) (.mk (Array.replicate (k * k) zero)) 60 c start

/-- The disc with radius `r` that touches the disc at `(qx, qy)` with radius `s` and the node `to`, on the left or right. -/
@[inline] def place (qx qy s : Float) (to : Node) (r : Float) (left : Bool) : Float × Float :=
  let vx := to.wx - to.k * qx
  let vy := to.wy - to.k * qy
  let len := (vx * vx + vy * vy).sqrt
  let u := if to.k > one then
      let d := len / to.k
      let z := one / to.k
      oneHalf * (d + (s - z) * (s + z + two * r) / d)
    else (oneHalf * (to.k * (s * s + two * s * r + qx * qx + qy * qy) + to.b) - r - to.wx * qx - to.wy * qy) / len
  let h2 := (s + r) * (s + r) - u * u
  let h := (if h2 > zero then h2.sqrt else zero) * (if left then one else (-one))
  (qx + (u * vx - h * vy) / len, qy + (u * vy + h * vx) / len)

/-- Everything that is fixed for a core. `fills`: the nodes of the discs in the faces. -/
structure Data where
  k : Nat
  faces : Faces
  /-- the faces once more, for `radii` -/
  flat : ByteArray
  steps : Array (Array Step)
  fills : Faces
  deriving Inhabited

/-- The outer node or the disc `i`. -/
def nodeAt (o : Outer) (d : FloatArray) (i : Nat) : Node := if i < 3 then o.node i else Node.disc (d.get! (3 * i)) (d.get! (3 * i + 1)) (d.get! (3 * i + 2))

@[inline] def radiusAt (d : FloatArray) (i : Nat) : Float := if i < 3 then zero else d.get! (3 * i + 2)

/-- A disc in the gap between the nodes `a`, `b`, `c`, written at the place `p`. -/
def faceDisc (o : Outer) (a b c p : Nat) (d : FloatArray) : FloatArray :=
  let ra := radiusAt d a
  let rb := radiusAt d b
  let rc := radiusAt d c
  -- next to a disc that is a point for all purposes: a copy of it reaches everything that it reaches
  let copy := if a > 2 && ra < tinyRadius then a else if b > 2 && rb < tinyRadius then b else if c > 2 && rc < tinyRadius then c else 0
  if copy > 0 then ((d.set! p (d.get! (3 * copy))).set! (p + 1) (d.get! (3 * copy + 1))).set! (p + 2) (d.get! (3 * copy + 2)) else
  if ra ≥ rb && ra ≥ rc then put a b (a + b + c) ra else if rb ≥ rc then put b c (a + b + c) rb else put c a (a + b + c) rc
where
  /-- `x` is the largest disc, `y` the next node -/
  put (x y s : Nat) (rx : Float) : FloatArray :=
    let angle := if assemble.twoSides a b c then o.angle (3 + x - s) else (-one)
    let ny := nodeAt o d y
    let rad := if angle ≥ zero then let t := (angle * oneHalf).tan; rx * (if t * t > tinyRatio then t * t else tinyRatio) else
      let ka := (nodeAt o d a).k
      let kb := (nodeAt o d b).k
      let kc := (nodeAt o d c).k
      one / (ka + kb + kc + two * (ka * kb + kb * kc + kc * ka).sqrt)
    let (u, v) := place (d.get! (3 * x)) (d.get! (3 * x + 1)) rx ny rad true
    ((d.set! p u).set! (p + 1) v).set! (p + 2) rad

/-- `f` discs in faces, from number `j` on. -/
def faceDiscs (o : Outer) (fills : Faces) : Nat → Nat → Nat → FloatArray → FloatArray
  | 0, _, _, d => d
  | f + 1, j, p, d => let (a, b, c) := fills[j]!; faceDiscs o fills f (j + 1) (p + 3) (faceDisc o a b c p d)

/-- Positions `(x, y, r)`, one after the other, of the discs of the core and in the faces. -/
def layout (D : Data) (o : Outer) (l : FloatArray) : FloatArray := Id.run do
  let k := D.k
  let mut d := FloatArray.mk (Array.replicate (3 * (k + 3 + D.fills.size)) zero)      -- with the outer nodes
  for i in [0:k] do d := d.set! (3 * (i + 3) + 2) (Float.exp (l.get! i))
  match o.start with
  | .corner px py dx dy =>
    let v := topDisc D.faces
    let r := d.get! (3 * v + 2)
    d := (d.set! (3 * v) (px + r * dx)).set! (3 * v + 1) (py + r * dy)
  | .outer i x y r => d := ((d.set! (3 * i) x).set! (3 * i + 1) y).set! (3 * i + 2) r
  for s in D.steps[o.start.id]! do
    let (x, y) := place (d.get! (3 * s.src)) (d.get! (3 * s.src + 1)) (d.get! (3 * s.src + 2)) (nodeAt o d s.to) (d.get! (3 * (s.new + 3) + 2)) s.left
    d := (d.set! (3 * (s.new + 3)) x).set! (3 * (s.new + 3) + 1) y
  if o.free then
    -- the size: the discs that touch the bottom
    if let .corner px py _ _ := o.start then
      let mut low := zero
      for (a, b, c) in D.faces do
        if a == 0 || b == 0 || c == 0 then
          for v in [a, b, c] do
            if v > 2 then
              let z := py - d.get! (3 * v + 1) + d.get! (3 * v + 2)
              if z > low then low := z
      let f := py / low
      for i in [3:k + 3] do
        d := ((d.set! (3 * i) (px + f * (d.get! (3 * i) - px))).set! (3 * i + 1) (py + f * (d.get! (3 * i + 1) - py))).set! (3 * i + 2) (f * d.get! (3 * i + 2))
  return faceDiscs o D.fills D.fills.size 0 (3 * (k + 3)) d

/-- Rounding, with radii that are larger by `more` units. -/
def rounded (d : FloatArray) (more : Nat) : Discs :=
  let m := d.size / 3 - 3
  go m 9 (Array.mkEmpty m)
where
  @[inline] round (x : Float) : Nat := (x * unit + oneHalf).floor.toUInt64.toNat
  go : Nat → Nat → Discs → Discs
    | 0, _, a => a
    | f + 1, i, a => go f (i + 3) (a.push ⟨round (d.get! i + shiftX), round (d.get! (i + 1) + shiftY), (d.get! (i + 2) * unit).toUInt64.toNat + more⟩)

def cold (k : Nat) : FloatArray := .mk (Array.replicate k (-one))

/-- Discs for a shape that pass all checks, if possible. -/
def discs (K : Kind) (D : Data) (J : Job) (a : Param) (start : FloatArray) : Option (Discs × FloatArray) := Id.run do
  let o := outer K a
  for (tol, more) in [(rough, 3), (fine, 2), (fine, 8), (fine, 64), (fine, 2000)] do
    let mut l := radii D.k D.flat o start tol
    if l.size == 0 then l := radii D.k D.flat o (cold D.k) tol
    if l.size == 0 then return none
    let d := rounded (layout D o l) more
    if shapeOK K J a d then return some (d, l)
  return none

/-- The mean of the logarithms of the radii of two proposals. -/
def between (d d' : Discs) : Nat → Nat → FloatArray → FloatArray
  | 0, _, l => l
  | f + 1, i, l => between d d' f (i + 1) (l.push (oneHalf * Float.log ((get d i).r.toFloat * (get d' i).r.toFloat * (perUnit * perUnit))))

/-- The source for a computation: starts between the two shapes that are known. -/
def source (K : Kind) (D : Data) (J : Job) : Source Unit Discs := fun _ a d d' =>
  (discs K D J a (between d d' D.k 0 (.mk (Array.mkEmpty D.k)))).map fun x => (x.1, (), ())

/-! ### Discs in the faces -/

structure Fills where
  nodes : Faces
  kids : Array Nat
  deriving Inhabited

partial def Fills.tree (F : Fills) (k i : Nat) : Tree :=
  let j := F.kids[i]!
  if j == 0 then .leaf (k + i) else .node (k + i) (F.tree k j) (F.tree k (j + 1)) (F.tree k (j + 2))

def Fills.expand (F : Fills) (k i : Nat) : Fills :=
  let (a, b, c) := F.nodes[i]!
  let v := k + 3 + i
  ⟨F.nodes ++ #[(a, b, v), (b, c, v), (c, a, v)], (F.kids.set! i F.nodes.size) ++ #[0, 0, 0]⟩

/-- Makes the trees larger until no leaf stands for more than one of `m` discs, for the shape. -/
partial def refine (k : Nat) (faces : Faces) (steps : Array (Array Step)) (m : Nat) (o : Outer) (l : FloatArray) (F : Fills) : Fills :=
  let d := layout ⟨k, faces, .empty, steps, F.nodes⟩ o l
  let r := fun j => d.get! (3 * (k + 3 + j) + 2)
  let all := Array.range F.nodes.size
  let leaf := all.foldl (fun b j => if F.kids[j]! == 0 && (b == F.nodes.size || r j > r b) then j else b) F.nodes.size
  let before := all.foldl (fun c j => if F.kids[j]! != 0 && r j ≥ r leaf then c + 1 else c) 0
  if before + 1 ≥ m || F.nodes.size > 200 then F else refine k faces steps m o l (F.expand k leaf)

def steps (k : Nat) (faces : Faces) (K : Kind) : Array (Array Step) :=
  let f := fun s => order k faces s
  match K with
  | .triangle => #[f (.corner 0 0 0 0), #[], #[]]
  | .corner => #[f (.corner 0 0 0 0), f (.outer 0 0 0 0), #[]]
  | .gap => #[#[], #[], f (.outer 1 0 0 0)]

/-- No discs in the faces are needed if `n = k`. -/
def noFills (n : Nat) (L : Leaf) : Fills := if n = L.k then ⟨#[], #[]⟩ else ⟨L.faces.toArray, Array.replicate L.faces.length 0⟩

/-- Trees for the faces, good for the given shapes. -/
def fills (K : Kind) (n : Nat) (L : Leaf) (st : Array (Array Step)) (at' : List Param) (F : Fills) : Fills := Id.run do
  let mut F := F
  if n - L.k ≤ 1 then return F
  for a in at' do
    let o := outer K a
    let l := radii L.k (flat L.faces) o (cold L.k) rough
    if l.size > 0 then F := refine L.k L.faces.toArray st (n - L.k) o l F
  return F

def trees (L : Leaf) (F : Fills) : List Tree := if F.nodes.size == 0 then [] else (List.range L.faces.length).map (F.tree L.k)

/-- The shapes in a table up to a depth. -/
def shapes : Nat → Table → List Param
  | _, .out => []
  | _, .stop _ => []
  | 0, .split _ _ m _ _ => [m]
  | f + 1, .split _ _ m l r => m :: (shapes f l ++ shapes f r)

/-- Discs for the corners of the roots. -/
def begins (K : Kind) (D : Data) (rs : List Root) (J : Job) : List (Begin Unit Discs) :=
  let known := (rs.flatMap fun r => [r.a₀, r.a₁, r.a₂]).eraseDups.map fun a => (a, ((discs K D J a (cold D.k)).map (·.1)).getD #[])
  let find := fun a => ((known.find? fun x => decide (x.1 = a)).map (·.2)).getD #[]
  rs.map fun r => ⟨find r.a₀, find r.a₁, find r.a₂, ()⟩

/-- The check with proposals that are computed. If it fails, the trees may be too small somewhere, and it is tried again with trees that are good for more shapes. -/
def prove (K : Kind) (n : Nat) (rs : List Root) (L : Leaf) : Bool :=
  let st := steps L.k L.faces.toArray K
  let corners := rs.flatMap fun r => [r.a₀, r.a₁, r.a₂]
  let try' := fun (F : Fills) =>
    let D : Data := ⟨L.k, L.faces.toArray, flat L.faces, st, F.nodes⟩
    checkCore true (source K D) K n rs L (trees L F) (L.k + F.nodes.size) (begins K D rs)
  let F := fills K n L st corners.eraseDups (noFills n L)
  try' F || (Nat.blt (L.k + 1) n && [3, 6, 9].any fun f => try' (fills K n L st (rs.flatMap fun r => shapes f r.table).eraseDups F))

/-! ### Greedy -/

/-- The curvature of a label for a shape. -/
def walkF (a b c o : Float) : List Nat → Float
  | [] => a + b + c + 2 * o
  | i :: p =>
    let w := a + b + c + 2 * o
    match i with
    | 0 => walkF w b c (o + b + c) p
    | 1 => walkF a w c (o + c + a) p
    | _ => walkF a b w (o + a + b) p

def curv (K : Kind) (p q : Float) : Label → Float :=
  let inv := fun (v : Float) => v + (1.0 + v * v).sqrt
  let s := fun i : Nat => match K with
    | .triangle => if i == 0 then inv ((1.0 - p * q) / (p + q)) else if i == 1 then inv p else inv q
    | _ => 1.0 / p
  let pw := fun (x : Float) (j : Nat) => (List.range j).foldl (fun a _ => a * x) 1.0
  fun
  | .incircle => 1
  | .chain i j => match K with
    | .triangle => pw (s i) (2 * j + 2)
    | _ => if j == 0 then 1 else pw (s i) (2 * j)
  | .gap i _ j w => match K with
    | .triangle => walkF 0 (pw (s i) (2 * j)) (pw (s i) (2 * j + 2)) (pw (s i) (2 * j + 1)) w
    | .corner => if j == 0 then walkF 0 (p * p) 1 p w else walkF 0 (pw (s i) (2 * j - 2)) (pw (s i) (2 * j)) (pw (s i) (2 * j - 1)) w
    | .gap => walkF p 1 ((q * q - p) / (1.0 + p)) q w

/-- The number `y` for a label, see `square?`. -/
def place? (K : Kind) (p q : Float) (l : Label) : Nat :=
  let y := match K, l with
    | .triangle, .chain i _ => let v := if i == 0 then (1.0 - p * q) / (p + q) else if i == 1 then p else q; v / (1.0 + v * v).sqrt
    | .corner, .chain _ (_ + 1) => p
    | _, _ => 1.0 / curv K p q l
  (1073741824.0 * y).toUInt64.toNat

/-- The next smaller discs. -/
def next (K : Kind) : Label → List Label
  | .incircle => [.chain 0 0, .chain 1 0, .chain 2 0]
  | .chain i j => [.chain i (j + 1), .gap i false j [], .gap i true j []]
  | .gap i b j w => match K with
    | _ => [.gap i b j (w ++ [0]), .gap i b j (w ++ [1]), .gap i b j (w ++ [2])]

/-- The `n` largest gasket discs for the shape, without the labels that are not `good`. -/
def largest (K : Kind) (n : Nat) (p q : Float) (good : Label → Bool) : List (Label × Nat) := Id.run do
  let first := match K with
    | .triangle => [Label.incircle]
    | .corner => [.chain 0 0]
    | .gap => [.gap 0 false 0 []]
  let mut todo := (first.map fun l => (curv K p q l, l)).toArray
  let mut out := #[]
  for _ in [0:n] do
    if todo.size == 0 then break
    let mut i := 0
    for j in [1:todo.size] do if todo[j]!.1 < todo[i]!.1 then i := j
    let (_, l) := todo[i]!
    out := out.push (l, place? K p q l)
    todo := (todo.set! i todo.back!).pop
    for l in next K l do if good l then todo := todo.push (curv K p q l, l)
  return out.toList

/-- Lists of discs for a cell: the largest ones for some shapes in it. -/
def labels (K : Kind) (n : Nat) (a₀ a₁ a₂ : Param) : List (List (Label × Nat)) :=
  let zero := match K with
    | .triangle => a₀.p + a₀.q == 0 || a₁.p + a₁.q == 0 || a₂.p + a₂.q == 0
    | .corner => a₀.p == 0 || a₁.p == 0 || a₂.p == 0
    | .gap => false
  let good : Label → Bool := fun l => !zero || match K, l with
    | .triangle, .chain 0 _ => false
    | .corner, .gap _ _ (_ + 1) _ => false
    | .triangle, .gap 0 .. => false
    | _, _ => true
  let ws : List (Float × Float × Float) := match K with
    | .corner => [(1, 0.5, 0.5), (1, 0, 0), (0, 0.5, 0.5), (3, 0.5, 0.5), (1, 1.5, 1.5)]
    | _ => [(1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (4, 1, 1), (1, 4, 1), (1, 1, 4)]
  (ws.map fun (x, y, z) =>
    let f := fun (g : Param → Nat) => (x * fl (g a₀) + y * fl (g a₁) + z * fl (g a₂)) / (x + y + z)
    largest K n (f (·.p)) (f (·.q)) good).eraseDups

/-- The edge that is cut: the longest one. -/
def edge (a₀ a₁ a₂ : Param) : Nat :=
  if a₁ = a₂ then 3 else
  let len := fun (a b : Param) => let x := dist a.p b.p; let y := dist a.q b.q; x * x + y * y
  let x := len a₀ a₁
  let y := len a₁ a₂
  let z := len a₂ a₀
  if x ≥ y && x ≥ z then 0 else if y ≥ z then 1 else 2

/-- The plan with all cells up to a depth. -/
def plan (K : Kind) (n : Nat) : Nat → Param → Param → Param → Plan
  | 0, a₀, a₁, a₂ => .stop (labels K n a₀ a₁ a₂)
  | f + 1, a₀, a₁, a₂ =>
    if empty K a₀ a₁ a₂ then .stop [] else
    let ls := labels K n a₀ a₁ a₂
    let mid := fun (a b : Param) => (⟨(a.p + b.p) / 2, (a.q + b.q) / 2⟩ : Param)
    match edge a₀ a₁ a₂ with
    | 0 => let m := mid a₀ a₁; .split ls 0 (plan K n f a₀ m a₂) (plan K n f m a₁ a₂)
    | 1 => let m := mid a₁ a₂; .split ls 1 (plan K n f a₁ m a₀) (plan K n f m a₂ a₀)
    | 2 => let m := mid a₂ a₀; .split ls 2 (plan K n f a₂ m a₁) (plan K n f m a₀ a₁)
    | _ => let m := mid a₀ a₁; .split ls 3 (plan K n f a₀ m m) (plan K n f m a₁ a₁)

/-- The tables for a region. -/
def roots (K : Kind) (n depth : Nat) : List Root := tables K n ((cover K).map fun (a, b, c) => plan K n depth a b c)

/-! ### One core that resists -/

/-- A plan for one core: a cell is cut where the core does not lose yet. -/
def alone (K : Kind) (n : Nat) (J : Job) (src : Source Unit Discs) : Nat → Param → Param → Param → Discs → Discs → Discs → Plan
  | 0, a₀, a₁, a₂, _, _, _ => .stop (labels K n a₀ a₁ a₂)
  | f + 1, a₀, a₁, a₂, d₀, d₁, d₂ =>
    if empty K a₀ a₁ a₂ then .stop [] else
    let ls := labels K n a₀ a₁ a₂
    if wins K n J ⟨a₀, a₁, a₂, lows K n a₀ a₁ a₂ ls⟩ d₀ d₁ d₂ then .stop ls else
    let cut := fun (e : Nat) (a b c : Param) (da db dc : Discs) => match middle a b with
      | none => Plan.stop ls
      | some m => match src () m da db with
        | none => .stop ls
        | some (d, _, _) => .split [] e (alone K n J src f a m c da d dc) (alone K n J src f m b c d db dc)
    match edge a₀ a₁ a₂ with
    | 0 => cut 0 a₀ a₁ a₂ d₀ d₁ d₂
    | 1 => cut 1 a₁ a₂ a₀ d₁ d₂ d₀
    | 2 => cut 2 a₂ a₀ a₁ d₂ d₀ d₁
    | _ => match middle a₀ a₁ with
      | none => .stop ls
      | some m => match src () m d₀ d₁ with
        | none => .stop ls
        | some (d, _, _) => .split [] 3 (alone K n J src f a₀ m m d₀ d d) (alone K n J src f m a₁ a₁ d d₁ d₁)

/-- The check of one core with its own table, cut at most `depth` times. The trees are good for the shapes of the tables `rs`. -/
def proveAlone (K : Kind) (n depth : Nat) (rs : List Root) (L : Leaf) : Bool :=
  let st := steps L.k L.faces.toArray K
  let corners := rs.flatMap fun r => [r.a₀, r.a₁, r.a₂]
  let F := fills K n L st (corners ++ rs.flatMap fun r => shapes 7 r.table).eraseDups (noFills n L)
  let D : Data := ⟨L.k, L.faces.toArray, flat L.faces, st, F.nodes⟩
  let T := trees L F
  let m := L.k + F.nodes.size
  let J := job L T m
  let ps := (rs.zip (begins K D rs J)).map fun (r, b) => alone K n J (source K D J) depth r.a₀ r.a₁ r.a₂ b.d₀ b.d₁ b.d₂
  checkCore false (source K D) K n (tables K n ps) L T m (begins K D rs)

/-- The check that is used: with the common table `rs`, then with an own table. -/
def pass (K : Kind) (n : Nat) (rs : List Root) (L : Leaf) : Bool := prove K n rs L || proveAlone K n 24 rs L

end Propose

end Cores

end Malfatti
