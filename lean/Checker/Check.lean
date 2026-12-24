import Checker.Leaf

/-!
# The checker

Everything here is computed with natural numbers (the table for greedy also with integers), without Mathlib, so that it runs in the kernel and in compiled code. Discs, cells and labels are
*proposals*: if a check says `true`, the core loses, whatever they were. `Modules.Cores.TableSound` proves this (`checkCore_sound`).

**Coordinates.** All regions are seen in the same way: node `0` is at the bottom, node `1` on the right, node `2` on the left. A disc has its centre at `(x, y)` and radius `r`, and with `S = x² + y² - r²`, `z = y - r`, `u = r + y - 2`
the disc reaches

* node `0` if `κ S / 2 + z ≤ 0` (`κ` = curvature of the node: `0` for a triangle, `t²` for a corner region, `k` for a gap),
* a side on the right if `q² z - 2 q x - u ≤ 0`, and on the left if `p² z + 2 p x - u ≤ 0`; for a triangle `p`, `q` are the tangents of half the angles at the bottom, for a corner region `p = q = t`,
* node `2` of a gap if `(s² - k) S / 2 + k z + 2 s x - u ≤ 0`; node `1` of a gap is the unit disc with centre `(0, 1)`.

A *cell* is a triangle of shapes. For a shape in the cell the discs are the means of the discs at the corners, with radii that are larger by a sum of `w_k w_l e_kl`.
-/

namespace Malfatti

namespace Cores

/-- The three kinds of regions. -/
inductive Kind
  | triangle
  | corner
  | gap
  deriving DecidableEq, Inhabited

/-- A shape, in units `2⁻¹⁶`: `(p, q)` for a triangle, `(t, t)` for a corner region, `(k, s)` for a gap. -/
structure Param where
  p : Nat
  q : Nat
  deriving DecidableEq, Inhabited

/-- A disc, in units `2⁻²⁰`: centre `(x - 64, y - 4)` and radius `r`. -/
structure IDisc where
  x : Nat
  y : Nat
  r : Nat
  deriving Inhabited

namespace Check

/-! ### Large constants

A number from `2^32` on in the code is read from a string every time it is used. With a name it is read once. -/

@[noinline] def c32 : Nat := 0x100000000
@[noinline] def c37 : Nat := 0x2000000000
@[noinline] def c38 : Nat := 0x4000000000
@[noinline] def c43 : Nat := 0x80000000000
@[noinline] def c53 : Nat := 0x20000000000000
@[noinline] def c53t : Nat := 0x60000000000000
@[noinline] def c75 : Nat := 0x8000000000000000000
@[noinline] def c74t : Nat := 0xc000000000000000000

/-! ### One shape -/

/-- The absolute difference. -/
@[inline] def dist (a b : Nat) : Nat := (a - b) + (b - a)

/-- Two discs overlap or touch. -/
@[inline] def overlap (d e : IDisc) : Bool :=
  let x := dist d.x e.x
  let y := dist d.y e.y
  let r := d.r + e.r
  Nat.ble (x * x + y * y) (r * r)

/-- The disc reaches the side on the right, `q² z ≤ 2 q x + u`. Units `2⁻⁵²`; `2^59 = 2 · 64 · 2^52`, `6 · 2^52` and `4 · 2^20` come from the origin of the coordinates. -/
@[inline] def reachRight (q : Nat) (d : IDisc) : Bool :=
  Nat.ble (q * q * d.y + q * c43 + c53t) (q * q * (0x400000 + d.r) + q * 0x20000 * d.x + c32 * (d.r + d.y))

/-- The disc reaches the side on the left, `p² z + 2 p x ≤ u`. -/
@[inline] def reachLeft (p : Nat) (d : IDisc) : Bool :=
  Nat.ble (p * p * d.y + p * 0x20000 * d.x + c53t) (p * p * (0x400000 + d.r) + p * c43 + c32 * (d.r + d.y))

/-- The square of the distance between the centre and the origin, in units `2⁻⁴⁰`. -/
@[inline] def norm (d : IDisc) : Nat :=
  let x := dist d.x 0x4000000
  let y := dist d.y 0x400000
  x * x + y * y

/-- The disc reaches the disc at the bottom with curvature `κ` (units `2⁻³²`): `κ (|q|² - r²) + 2 y ≤ 2 r`. Units `2⁻⁷²`; `2^75 = 2 · 4 · 2^72`. -/
@[inline] def reachBottom (κ : Nat) (d : IDisc) : Bool :=
  Nat.ble (κ * norm d + c53 * d.y) (κ * (d.r * d.r) + c53 * d.r + c75)

/-- The disc reaches the node `2` of a gap, `(s² - k) S + 2 k z + 4 s x ≤ 2 u`. Units `2⁻⁷²`, `k` and `s` in units `2⁻¹⁶`. At the corners of a cell the curvature `(s² - k) / (1 + k)` of the node can be negative. -/
def reachThird (k s : Nat) (d : IDisc) : Bool :=
  decide (((s * s : Nat) - (0x10000 * k : Nat) : Int) * ((norm d : Int) - (d.r * d.r : Nat)) + (c37 * k * d.y + c38 * s * d.x + c74t : Nat)
    ≤ (c37 * k * (0x400000 + d.r) + c38 * 0x4000000 * s + c53 * (d.r + d.y) : Nat))

/-- The unit disc with centre `(0, 1)`. -/
def unitDisc : IDisc := ⟨0x4000000, 0x500000, 0x100000⟩

/-- The disc reaches the outer node for the shape. -/
def reach (K : Kind) (a : Param) (node : Nat) (d : IDisc) : Bool :=
  match K, node with
  | .triangle, 0 => Nat.ble d.y (d.r + 0x400000)
  | .corner, 0 => reachBottom (a.p * a.p) d
  | .gap, 0 => reachBottom (0x10000 * a.p) d
  | .gap, 1 => overlap unitDisc d
  | _, 1 => reachRight a.q d
  | .gap, _ => reachThird a.p a.q d
  | _, _ => reachLeft a.p d

/-! ### How much the discs have to grow -/

/-- For numbers at the corners `0, 1, 2` of a cell, or at the pairs `01, 02, 12` of corners. -/
structure Three where
  a : Nat
  b : Nat
  c : Nat
  deriving Inhabited

@[inline] def Three.max (x : Three) : Nat := Nat.max x.a (Nat.max x.b x.c)
@[inline] def Three.map₂ (f : Nat → Nat → Nat) (x y : Three) : Three := ⟨f x.a y.a, f x.b y.b, f x.c y.c⟩

/-- `d(q²) dz - 2 dq dx` is negative by at most this, for `q' ≤ q`: `(q - q') (2 (x - x') - (q + q') (z - z'))`. Units `2⁻⁵²`. -/
@[inline] def bendRight (q q' : Nat) (d d' : IDisc) : Nat :=
  (q - q') * ((0x20000 * d.x + (q + q') * (d'.y + d.r)) - (0x20000 * d'.x + (q + q') * (d.y + d'.r)))

/-- The same on the left: `(p - p') (2 (x' - x) - (p + p') (z - z'))`. -/
@[inline] def bendLeft (p p' : Nat) (d d' : IDisc) : Nat :=
  (p - p') * ((0x20000 * d'.x + (p + p') * (d'.y + d.r)) - (0x20000 * d.x + (p + p') * (d.y + d'.r)))

/-- How much the discs `d`, `d'` at two corners have to grow to reach a side. One of the two terms is zero. `m` = how far a disc is below the line `y = 0`, `c = 1 + min q²`. -/
@[inline] def growSide (bend : Nat → Nat → IDisc → IDisc → Nat) (c m : Nat) (q q' : Nat) (d d' : IDisc) : Nat :=
  let e := dist q q'
  (bend q q' d d' + bend q' q d' d + e * e * m) / c + 1

/-- Growth for a side, for the three pairs of corners. -/
@[inline] def growSides (bend : Nat → Nat → IDisc → IDisc → Nat) (q₀ q₁ q₂ : Nat) (d₀ d₁ d₂ : IDisc) : Three :=
  let q := Nat.min q₀ (Nat.min q₁ q₂)
  let c := c32 + q * q
  let m := Nat.max (d₀.r + 0x400000 - d₀.y) (Nat.max (d₁.r + 0x400000 - d₁.y) (d₂.r + 0x400000 - d₂.y))
  ⟨growSide bend c m q₀ q₁ d₀ d₁, growSide bend c m q₀ q₂ d₀ d₂, growSide bend c m q₁ q₂ d₁ d₂⟩

/-- `x² + y² - r²` for the difference of two discs. -/
def sigma (d d' : IDisc) : Int :=
  let x := dist d.x d'.x
  let y := dist d.y d'.y
  let r := dist d.r d'.r
  (x * x + y * y : Nat) - (r * r : Nat)

/-- `|q|² - r²` -/
def power (d : IDisc) : Int := (norm d : Int) - (d.r * d.r : Nat)

/-- Growth for the disc at the bottom. The curvature is `κ`, or `t²` if `sq`. The condition is `κ S + 2 z ≤ 0`; units `2⁻⁷²`. -/
def growBottom (sq : Bool) (a₀ a₁ a₂ : Nat) (d₀ d₁ d₂ : IDisc) : Three :=
  let κ : Nat → Nat := fun a => bif sq then a * a else 0x10000 * a
  let top := Nat.max (κ a₀) (Nat.max (κ a₁) (κ a₂))
  let s₀₁ := sigma d₀ d₁
  let s₀₂ := sigma d₀ d₂
  let s₁₂ := sigma d₁ d₂
  -- `S` is at least `-m` for all shapes in the cell
  let m := (max (-power d₀) (max (-power d₁) (-power d₂))).toNat + (max s₀₁ (max s₀₂ s₁₂)).toNat
  let pair := fun (a a' : Nat) (d d' : IDisc) (s : Int) =>
    let e := dist a a'
    (-(((κ a : Int) - κ a') * (power d - power d'))).toNat + (bif sq then e * e * m else 0) + top * (-s).toNat
  let f := fun x : Nat => x / c53 + 1
  ⟨f (pair a₀ a₁ d₀ d₁ s₀₁), f (pair a₀ a₂ d₀ d₂ s₀₂), f (pair a₁ a₂ d₁ d₂ s₁₂)⟩

/-- Growth for the node `2` of a gap: the condition is `s² S + k (2 z - S) + 4 s x - 2 u ≤ 0`; units `2⁻⁷²`. -/
def growThird (a₀ a₁ a₂ : Param) (d₀ d₁ d₂ : IDisc) : Three :=
  let κ : Param → Nat := fun a => a.q * a.q - 0x10000 * a.p
  let top := Nat.max (κ a₀) (Nat.max (κ a₁) (κ a₂))
  let s₀₁ := sigma d₀ d₁
  let s₀₂ := sigma d₀ d₂
  let s₁₂ := sigma d₁ d₂
  let m := (max (-power d₀) (max (-power d₁) (-power d₂))).toNat + (max s₀₁ (max s₀₂ s₁₂)).toNat
  let pair := fun (a a' : Param) (d d' : IDisc) (s : Int) =>
    let e := dist a.q a'.q
    let dz : Int := ((d.y : Int) - d.r) - ((d'.y : Int) - d'.r)
    let dS := power d - power d'
    let lin : Int := ((a.q * a.q : Nat) - (a'.q * a'.q : Nat) : Int) * dS + 0x10000 * ((a.p : Int) - a'.p) * (0x200000 * dz - dS)
      + c38 * ((a.q : Int) - a'.q) * ((d.x : Int) - d'.x)
    (-lin).toNat + e * e * m + top * (-s).toNat
  let f := fun x : Nat => x / c53 + 1
  ⟨f (pair a₀ a₁ d₀ d₁ s₀₁), f (pair a₀ a₂ d₀ d₂ s₀₂), f (pair a₁ a₂ d₁ d₂ s₁₂)⟩

/-- Growth of a disc that touches an outer node. -/
def grow (K : Kind) (a₀ a₁ a₂ : Param) (node : Nat) (d₀ d₁ d₂ : IDisc) : Three :=
  match K, node with
  | .triangle, 0 => ⟨0, 0, 0⟩
  | .corner, 0 => growBottom true a₀.p a₁.p a₂.p d₀ d₁ d₂
  | .gap, 0 => growBottom false a₀.p a₁.p a₂.p d₀ d₁ d₂
  | .gap, 1 => ⟨0, 0, 0⟩
  | _, 1 => growSides bendRight a₀.q a₁.q a₂.q d₀ d₁ d₂
  | .gap, _ => growThird a₀ a₁ a₂ d₀ d₁ d₂
  | _, _ => growSides bendLeft a₀.p a₁.p a₂.p d₀ d₁ d₂

/-! ### A core with discs for its faces -/

/-- Which disc is used where in a face, see `Fill`. -/
inductive Tree
  | leaf (i : Nat)
  | node (i : Nat) (a b c : Tree)
  deriving Inhabited

/-- What has to touch for the tree in the gap between the nodes `p`, `q`, `s`; disc `i` is node `i + 3`. -/
def Tree.contacts (p q s : Nat) : Tree → List (Nat × Nat)
  | leaf i => [(p, i), (q, i), (s, i)]
  | node i a b c => (p, i) :: (q, i) :: (s, i) :: (a.contacts p q (i + 3) ++ (b.contacts q s (i + 3) ++ c.contacts s p (i + 3)))

def Tree.leaves : Tree → List Nat
  | leaf i => [i]
  | node _ a b c => a.leaves ++ (b.leaves ++ c.leaves)

def Tree.inner : Tree → List Nat
  | leaf _ => []
  | node i a b c => i :: (a.inner ++ (b.inner ++ c.inner))

/-- What has to be checked for a core: pairs of discs, for every disc the outer nodes that it touches, and the discs in the faces. -/
structure Job where
  k : Nat
  /-- pairs of discs -/
  pairs : List (Nat × Nat)
  /-- disc and outer node -/
  outer : List (Nat × Nat)
  /-- the outer nodes of every disc, for the discs `0, 1, …` -/
  touch : Array (List Nat)
  inner : List Nat
  leaves : List Nat

/-- All contacts, as pairs (node, disc). -/
def contacts (L : Leaf) (F : List Tree) : List (Nat × Nat) :=
  L.edges.map (fun e => bif Nat.ble 3 e.2 then (e.1, e.2 - 3) else (e.2, e.1 - 3)) ++ (L.faces.zip F).flatMap fun x => x.2.contacts x.1.1 x.1.2.1 x.1.2.2

/-- The job for the core `L` with the trees `F`, for `m` discs altogether. -/
def job (L : Leaf) (F : List Tree) (m : Nat) : Job :=
  let c := contacts L F
  let outer := (c.filter fun e => Nat.blt e.1 3).map fun e => (e.2, e.1)
  { k := L.k
    pairs := (c.filter fun e => Nat.ble 3 e.1).map fun e => (e.1 - 3, e.2)
    outer
    touch := ((List.range m).map fun i => (outer.filter fun e => Nat.beq e.1 i).map (·.2)).toArray
    inner := F.flatMap Tree.inner
    leaves := F.flatMap Tree.leaves }

/-! ### One shape and one cell -/

abbrev Discs := Array IDisc

@[inline] def get (d : Discs) (i : Nat) : IDisc := d.getD i ⟨0, 0, 0⟩

/-- All contacts at one shape. -/
def shapeOK (K : Kind) (J : Job) (a : Param) (d : Discs) : Bool :=
  (J.pairs.all fun e => overlap (get d e.1) (get d e.2)) && J.outer.all fun e => reach K a e.2 (get d e.1)

/-- The growth of the disc `i`. -/
@[inline] def growth (K : Kind) (J : Job) (a₀ a₁ a₂ : Param) (d₀ d₁ d₂ : Discs) (i : Nat) : Three :=
  (J.touch.getD i []).foldl (fun e node => e.map₂ Nat.max (grow K a₀ a₁ a₂ node (get d₀ i) (get d₁ i) (get d₂ i))) ⟨0, 0, 0⟩

/-- The square of the radius of a disc with growth is at most the mean of `sq` plus the sum of `w_k w_l (more_kl - less_kl)`. Units `2⁻⁴⁰`. -/
structure Square where
  sq : Three
  more : Three
  less : Three
  deriving Inhabited

@[inline] def sqDist (a b : Nat) : Nat := let d := dist a b; d * d

@[inline] def square (e : Three) (r₀ r₁ r₂ : Nat) : Square :=
  let top := 2 * Nat.max r₀ (Nat.max r₁ r₂) + e.max / 3 + 1
  ⟨⟨r₀ * r₀, r₁ * r₁, r₂ * r₂⟩, ⟨e.a * top, e.b * top, e.c * top⟩, ⟨sqDist r₀ r₁, sqDist r₀ r₂, sqDist r₁ r₂⟩⟩

@[inline] def Square.add (x y : Square) : Square := ⟨x.sq.map₂ (· + ·) y.sq, x.more.map₂ (· + ·) y.more, x.less.map₂ (· + ·) y.less⟩

/-- The square for the disc `i`. -/
@[inline] def squareOf (K : Kind) (J : Job) (a₀ a₁ a₂ : Param) (d₀ d₁ d₂ : Discs) (i : Nat) : Square :=
  square (growth K J a₀ a₁ a₂ d₀ d₁ d₂ i) (get d₀ i).r (get d₁ i).r (get d₂ i).r

/-- The sum of the squares of the discs `0, …, i - 1`. -/
def squareSum (f : Nat → Square) : Nat → Square
  | 0 => ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  | i + 1 => (squareSum f i).add (f i)

/-- The sum of `w_k s_k` is larger than the sum of `w_k w_l e_kl` for all weights `w`, if all `s_k` are positive. -/
@[inline] def covers (s e : Three) : Bool :=
  Nat.blt 0 s.a && Nat.blt 0 s.b && Nat.blt 0 s.c &&
  ((Nat.ble e.a (s.a + s.b) && Nat.ble e.b (s.a + s.c) && Nat.ble e.c (s.b + s.c)) || Nat.blt e.max (3 * Nat.min s.a (Nat.min s.b s.c)))

/-- The sum of `(v - τ)⁺`. -/
def above (τ : Nat) (l : List Nat) : Nat := l.foldl (fun s v => s + (v - τ)) 0

/-- Insertion into a descending list. -/
def insertDown (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: l => bif Nat.ble x v then v :: x :: l else x :: insertDown v l

/-- A number that is not smaller than the numbers in `leaves`: the best choice is the `m`-th largest number. -/
def tau (m : Nat) (inner leaves : List Nat) : Nat := Nat.max (leaves.foldl Nat.max 0) ((inner.foldr insertDown []).getD (m - 1) 0)

/-- At most this is the sum of `m` numbers, each of `inner` at most once, those in `leaves` again and again. -/
def best (m : Nat) (inner leaves : List Nat) : Nat :=
  let τ := tau m inner leaves
  m * τ + above τ inner

/-- Lower bounds for greedy with `N` discs, at the corners of the cell, in units `2⁻⁴⁰`. -/
structure Cell where
  a₀ : Param
  a₁ : Param
  a₂ : Param
  /-- for `N = 0, 1, …` some bounds -/
  low : Array (List Three)
  deriving Inhabited

/-- Greedy with `N` discs is better than the core with `N - k` discs in its faces, for all shapes in the cell: `s` for the discs of the core, `t` for the discs in the faces. -/
@[inline] def winsFor (c : Cell) (N : Nat) (sq more less : Three) : Bool :=
  (c.low.getD N []).any fun l => covers (l.map₂ Nat.sub sq) (more.map₂ Nat.sub less)

/-- The sum of the radii squared of the first discs. -/
def areaOf (d : Discs) : Nat → Nat
  | 0 => 0
  | i + 1 => areaOf d i + (get d i).r * (get d i).r

/-- Greedy wins in the cell for all numbers of discs from `k` to `n`. -/
def wins (K : Kind) (n : Nat) (J : Job) (c : Cell) (d₀ d₁ d₂ : Discs) : Bool :=
  -- a quick look at the corners
  let x₀ := areaOf d₀ J.k
  let x₁ := areaOf d₁ J.k
  let x₂ := areaOf d₂ J.k
  bif (c.low.getD J.k []).any fun l => Nat.blt x₀ l.a && Nat.blt x₁ l.b && Nat.blt x₂ l.c then
    let f := squareOf K J c.a₀ c.a₁ c.a₂ d₀ d₁ d₂
    let s := squareSum f J.k
    winsFor c J.k s.sq s.more s.less &&
    (Nat.ble n J.k ||
      let inner := J.inner.map f
      let leaves := J.leaves.map f
      let sum := fun (m : Nat) (g : Square → Nat) => best m (inner.map g) (leaves.map g)
      (List.range (n - J.k)).all fun m =>
        winsFor c (J.k + (m + 1))
          ⟨s.sq.a + sum (m + 1) (·.sq.a), s.sq.b + sum (m + 1) (·.sq.b), s.sq.c + sum (m + 1) (·.sq.c)⟩
          ⟨s.more.a + sum (m + 1) (fun q => q.more.a - q.less.a), s.more.b + sum (m + 1) (fun q => q.more.b - q.less.b), s.more.c + sum (m + 1) (fun q => q.more.c - q.less.c)⟩
          s.less)
  else false

/-! ### All cells -/

/-- The cells of shapes. A cell is cut in the middle of an edge, a cell with two equal corners (a segment) in the middle. -/
inductive Table
  /-- There is no shape here. -/
  | out
  | stop (c : Cell)
  | split (c : Cell) (e : Nat) (m : Param) (l r : Table)
  deriving Inhabited

/-- Where discs come from: `none` = this cell should be done, otherwise discs for the new shape. `σ` is anything (a certificate, or data for a computation), `δ` is a set of discs in some form. -/
abbrev Source (σ δ : Type) := σ → Param → δ → δ → Option (δ × σ × σ)

/-- Greedy wins in all cells of the table. `ok` checks the discs for a shape, `win` a cell. If `eager`, every cell is tried, otherwise only if the source says so. -/
@[specialize] def go {σ δ : Type} (eager : Bool) (src : Source σ δ) (ok : Param → δ → Bool) (win : Cell → δ → δ → δ → Bool) : Table → σ → δ → δ → δ → Bool
  | .out, _, _, _, _ => true
  | .stop c, _, d₀, d₁, d₂ => win c d₀ d₁ d₂
  | .split c e m l r, s, d₀, d₁, d₂ =>
    (eager && win c d₀ d₁ d₂) ||
    match e with
    | 0 => match src s m d₀ d₁ with
      | none => win c d₀ d₁ d₂
      | some (d, s, s') => ok m d && (go eager src ok win l s d₀ d d₂ && go eager src ok win r s' d d₁ d₂)
    | 1 => match src s m d₁ d₂ with
      | none => win c d₀ d₁ d₂
      | some (d, s, s') => ok m d && (go eager src ok win l s d₁ d d₀ && go eager src ok win r s' d d₂ d₀)
    | 2 => match src s m d₂ d₀ with
      | none => win c d₀ d₁ d₂
      | some (d, s, s') => ok m d && (go eager src ok win l s d₂ d d₁ && go eager src ok win r s' d d₀ d₁)
    | _ => match src s m d₀ d₁ with
      | none => win c d₀ d₁ d₂
      | some (d, s, s') => ok m d && (go eager src ok win l s d₀ d d && go eager src ok win r s' d d₁ d₁)

/-- A cell that contains a part of the shapes, with its table. -/
structure Root where
  a₀ : Param
  a₁ : Param
  a₂ : Param
  table : Table
  deriving Inhabited

/-- Discs for the corners of a root, and the source for the cells in it. -/
structure Begin (σ δ : Type) where
  d₀ : δ
  d₁ : δ
  d₂ : δ
  s : σ

/-- Greedy wins for all shapes. -/
@[specialize] def goRoots {σ δ : Type} (eager : Bool) (src : Source σ δ) (ok : Param → δ → Bool) (win : Cell → δ → δ → δ → Bool) : List Root → List (Begin σ δ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | r :: rs, b :: bs => ok r.a₀ b.d₀ && (ok r.a₁ b.d₁ && (ok r.a₂ b.d₂ && (go eager src ok win r.table b.s b.d₀ b.d₁ b.d₂ && goRoots eager src ok win rs bs)))

/-- The numbers are different from each other and from the bits of `seen`. -/
def distinct (seen : Nat) : List Nat → Bool
  | [] => true
  | x :: l => Nat.beq (Nat.shiftRight seen x % 2) 0 && distinct (Nat.lor seen (2 ^ x)) l

/-- The core `L` with the trees `F` makes sense for `m` discs; with `n = k` discs the faces stay empty. -/
def fits (n : Nat) (L : Leaf) (F : List Tree) (m : Nat) : Bool :=
  (L.edges.all fun e => Nat.ble 3 e.1 || Nat.ble 3 e.2) && (((contacts L F).all fun e => Nat.blt e.2 m) && (Nat.ble L.k m &&
    (Nat.beq n L.k || (Nat.beq F.length L.faces.length && distinct 0 (L.faces.map fun t => (32 * t.1 + t.2.1) * 32 + t.2.2)))))

/-- Greedy wins against the core `L` with up to `n` discs, for all shapes of the region: the check with lists of discs. -/
def checkCore {σ : Type} (eager : Bool) (src : Job → Source σ Discs) (K : Kind) (n : Nat) (roots : List Root) (L : Leaf) (F : List Tree) (m : Nat) (b : Job → List (Begin σ Discs)) : Bool :=
  let J := job L F m
  fits n L F m && goRoots eager (src J) (shapeOK K J) (wins K n J) roots (b J)

/-! ### Greedy: the table -/

/-- A disc of the gasket. For a gap only `gap 0 false 0 p` is used. -/
inductive Label
  | incircle
  | chain (i j : Nat)
  | gap (i : Nat) (b : Bool) (j : Nat) (p : List Nat)
  deriving DecidableEq, Inhabited

/-- Upper bounds, in units `2⁻³⁰`, at the corners of a cell for convex functions. -/
@[inline] def up (a b : Nat) : Nat := (a * b) / 0x40000000 + 1

def Three.add (x y : Three) : Three := x.map₂ (· + ·) y
def Three.mul (x y : Three) : Three := x.map₂ up y
def Three.one : Three := ⟨0x40000000, 0x40000000, 0x40000000⟩

/-- Upper bounds for the powers. -/
def Three.pow (x : Three) : Nat → Three
  | 0 => .one
  | j + 1 => (x.pow j).mul x

/-- The curvature of the disc in a gap: `a`, `b`, `c` for the nodes, `o` for the circle through the contact points. -/
def walk (a b c o : Three) : List Nat → Three
  | [] => ((a.add b).add c).add (o.add o)
  | i :: p =>
    let w := ((a.add b).add c).add (o.add o)
    match i with
    | 0 => walk w b c ((o.add b).add c) p
    | 1 => walk a w c ((o.add c).add a) p
    | _ => walk a b w ((o.add a).add b) p

/-- `B x y ≥ 1` for all pairs of corners. -/
def pairs3 (B : Nat → Nat → Bool) : Bool := B 0 0 && B 1 1 && B 2 2 && B 0 1 && B 0 2 && B 1 2

def Three.get (x : Three) : Nat → Nat
  | 0 => x.a
  | 1 => x.b
  | _ => x.c

/-- `σ ≥ v + √(1 + v²)` for the mean `σ` of `s` and the mean `v` of `v` (units `2⁻³⁰`). -/
def invOK (v s : Three) : Bool :=
  pairs3 fun k l => Nat.ble (0x1000000000000000 + v.get k * s.get l + v.get l * s.get k) (s.get k * s.get l)

/-- `v + √(1 + v²)`, rounded up. -/
def invOf (v : Three) : Three :=
  let f := fun x => x + Nat.sqrt (0x1000000000000000 + x * x) + 2
  ⟨f v.a, f v.b, f v.c⟩

/-- `(1 - p q) / (p + q)`, rounded up. -/
def thirdOf (a₀ a₁ a₂ : Param) : Three :=
  let f := fun a : Param => ((0x100000000 - a.p * a.q) * 0x4000) / (a.p + a.q) + 1
  ⟨f a₀, f a₁, f a₂⟩

/-- `(p + q) v + p q ≥ 1` for the means. -/
def thirdOK (a : Nat → Param) (v : Three) : Bool :=
  pairs3 fun k l => Nat.ble 0x800000000000 (((a k).p + (a k).q) * v.get l + ((a l).p + (a l).q) * v.get k + 0x4000 * ((a k).p * (a l).q + (a l).p * (a k).q))

def pick (a₀ a₁ a₂ : Param) : Nat → Param
  | 0 => a₀
  | 1 => a₁
  | _ => a₂

/-- Upper bounds for the tangent of half the angle `i` of a triangle. -/
def tans (a₀ a₁ a₂ : Param) : Nat → Option Three
  | 0 =>
    let v := thirdOf a₀ a₁ a₂
    bif Nat.blt 0 (a₀.p + a₀.q) && Nat.blt 0 (a₁.p + a₁.q) && Nat.blt 0 (a₂.p + a₂.q) && thirdOK (pick a₀ a₁ a₂) v then some v else none
  | 1 => some ⟨0x4000 * a₀.p, 0x4000 * a₁.p, 0x4000 * a₂.p⟩
  | _ => some ⟨0x4000 * a₀.q, 0x4000 * a₁.q, 0x4000 * a₂.q⟩

/-- Bounds for `1 / t_i`, or for a gap the curvature of the node `2`. -/
def atoms (K : Kind) (a₀ a₁ a₂ : Param) : Nat → Option Three
  | i =>
    match K with
    | .triangle =>
      match tans a₀ a₁ a₂ i with
      | some v => let s := invOf v; bif invOK v s then some s else none
      | none => none
    | .corner =>
      let f := fun a : Param => 0x400000000000 / a.p + 1
      let s : Three := ⟨f a₀, f a₁, f a₂⟩
      let a := pick a₀ a₁ a₂
      bif Nat.blt 0 a₀.p && Nat.blt 0 a₁.p && Nat.blt 0 a₂.p && pairs3 (fun k l => Nat.ble 0x800000000000 (s.get k * (a l).p + s.get l * (a k).p)) then some s else none
    | .gap =>
      let f := fun a : Param => ((a.q * a.q - 0x10000 * a.p) * 0x4000) / (0x10000 + a.p) + 1
      let l : Three := ⟨f a₀, f a₁, f a₂⟩
      let a := pick a₀ a₁ a₂
      bif pairs3 (fun i j => Nat.ble (0x8000 * ((a i).q * (a j).q + 0x100000000)) ((0x10000 + (a i).p) * (0x40000000 + l.get j) + (0x10000 + (a j).p) * (0x40000000 + l.get i)))
      then some l else none

/-- Bounds for the curvature of a gasket disc in the cell. -/
def curvature (K : Kind) (a₀ a₁ a₂ : Param) (at' : Nat → Option Three) : Label → Option Three
  | .incircle => match K with | .triangle => some .one | _ => none
  | .chain i j =>
    match K, i, j with
    | .corner, 0, 0 => some .one
    | _, _, _ => none
  | .gap i b j p =>
    bif p.all fun x => Nat.blt x 3 then
      match K with
      | .triangle => bif Nat.blt i 3 then (at' i).map fun s => walk ⟨0, 0, 0⟩ (s.pow (2 * j)) (s.pow (2 * j + 2)) (s.pow (2 * j + 1)) p else none
      | .corner => match i, j with
        | 0, 0 =>
          let t : Three := ⟨0x4000 * a₀.p, 0x4000 * a₁.p, 0x4000 * a₂.p⟩
          some (walk ⟨0, 0, 0⟩ (t.pow 2) .one t p)
        | 0, j + 1 => (at' 0).map fun s => walk ⟨0, 0, 0⟩ (s.pow (2 * j)) (s.pow (2 * j + 2)) (s.pow (2 * j + 1)) p
        | _, _ => none
      | .gap => match i, b, j with
        | 0, false, 0 =>
          (at' 0).map fun l => walk ⟨0x4000 * a₀.p, 0x4000 * a₁.p, 0x4000 * a₂.p⟩ .one l ⟨0x4000 * a₀.q, 0x4000 * a₁.q, 0x4000 * a₂.q⟩ p
        | _, _, _ => none
    else none

/-- `1 / c² ≥ y² (3 - 2 y c)` for every `y ≥ 0` (units `2⁻³⁰` for `y` and `c`, `2⁻⁴⁰` for the result, rounded down). -/
def tangent (y c : Nat) : Int := ((y * y : Nat) : Int) * (0x3000000000000000 - (2 * y * c : Nat)) / 0x100000000000000000000

structure IThree where
  a : Int
  b : Int
  c : Int

/-- `t^m ≥ τ^(m-1) (m l - (m - 1) τ)` for `t ≥ l` and `τ, t ≥ 0`, `m ≥ 4`. Units `2⁻³⁰` for `τ` and `l`, `2⁻⁴⁰` for the result, rounded down. -/
def powTangent (m τ : Nat) (l : Int) : Int := ((τ ^ (m - 1) : Nat) : Int) * (m * l - ((m - 1) * τ : Nat)) / ((2 ^ (30 * m - 40) : Nat) : Int)

/-- For `v = tan (X / 2)` the number `t = √(1 + v²) - v` is at least `α - (1 - β) v`, if `α² + β² ≤ 1`. -/
def tanTangent (β α : Nat) (v : Nat) : Int := ((0x40000000 * α : Nat) - ((0x40000000 - β) * v : Nat) : Int) / 0x40000000

/-- A lower bound for the square of the radius of a gasket disc in the cell. The number `y` is the proposal for the place where the bound is good: `v / √(1 + v²)` or `t` for the discs of a chain, `1 / c` for the
others. -/
def square? (K : Kind) (a₀ a₁ a₂ : Param) (at' : Nat → Option Three) (l : Label) (y : Nat) : Option IThree :=
  let other := (curvature K a₀ a₁ a₂ at' l).map fun c => (⟨tangent y c.a, tangent y c.b, tangent y c.c⟩ : IThree)
  match K, l with
  | .triangle, .chain i j =>
    bif Nat.blt i 3 && Nat.ble y 0x40000000 then
      let α := Nat.sqrt (0x1000000000000000 - y * y)
      let τ := (0x40000000 - y) * 0x40000000 / α
      (tans a₀ a₁ a₂ i).map fun v => ⟨powTangent (4 * j + 4) τ (tanTangent y α v.a), powTangent (4 * j + 4) τ (tanTangent y α v.b), powTangent (4 * j + 4) τ (tanTangent y α v.c)⟩
    else none
  | .corner, .chain 0 (j + 1) => some ⟨powTangent (4 * j + 4) y (0x4000 * a₀.p), powTangent (4 * j + 4) y (0x4000 * a₁.p), powTangent (4 * j + 4) y (0x4000 * a₂.p)⟩
  | _, _ => other

/-- Sums of the bounds for the discs in the list; it ends at the first label that has no bound. -/
def sums (K : Kind) (a₀ a₁ a₂ : Param) (at' : Nat → Option Three) (s : IThree) : List (Label × Nat) → List IThree
  | [] => [s]
  | (l, y) :: t =>
    match square? K a₀ a₁ a₂ at' l y with
    | none => [s]
    | some c => s :: sums K a₀ a₁ a₂ at' ⟨s.a + c.a, s.b + c.b, s.c + c.c⟩ t

/-- The bounds for greedy from lists of different gasket discs. -/
def lows (K : Kind) (n : Nat) (a₀ a₁ a₂ : Param) (ls : List (List (Label × Nat))) : Array (List Three) :=
  let at' := atoms K a₀ a₁ a₂
  let all := ls.map fun l => bif decide (l.map (·.1)).Nodup then (sums K a₀ a₁ a₂ at' ⟨0, 0, 0⟩ l).toArray else #[]
  ((List.range (n + 1)).map fun N => all.filterMap fun s =>
    match s[N]? with
    | none => none
    | some x => bif decide (0 ≤ x.a) && decide (0 ≤ x.b) && decide (0 ≤ x.c) then some ⟨x.a.toNat, x.b.toNat, x.c.toNat⟩ else none).toArray

/-- There is no shape in the cell: `q² + 2 p q > 1` in a triangle, `(k + 1)² > 1 + s²` in a gap. At a corner where `p = 0` (triangle) or `s = 0` (gap) there may be equality, because every shape has some weight at
another corner. -/
def empty (K : Kind) (a₀ a₁ a₂ : Param) : Bool :=
  let a := pick a₀ a₁ a₂
  match K with
  | .triangle =>
    let B := fun k l => (a k).q * (a l).q + (a k).p * (a l).q + (a l).p * (a k).q
    let strict := fun k => Nat.beq (a k).p 0 || Nat.blt 0x100000000 (B k k)
    pairs3 (fun k l => Nat.ble 0x100000000 (B k l)) && strict 0 && strict 1 && strict 2
  | .corner => false
  | .gap =>
    let strict := fun k => Nat.beq (a k).q 0 || Nat.blt (0x100000000 + (a k).q * (a k).q) ((0x10000 + (a k).p) * (0x10000 + (a k).p))
    pairs3 (fun k l => Nat.ble (0x100000000 + (a k).q * (a l).q) ((0x10000 + (a k).p) * (0x10000 + (a l).p))) && strict 0 && strict 1 && strict 2

/-- What a table is built from. -/
inductive Plan
  | stop (ls : List (List (Label × Nat)))
  | split (ls : List (List (Label × Nat))) (e : Nat) (l r : Plan)
  deriving Inhabited

/-- The middle of two shapes, if it is a shape in units `2⁻¹⁶`. -/
def middle (a b : Param) : Option Param :=
  bif Nat.beq ((a.p + b.p) % 2) 0 && Nat.beq ((a.q + b.q) % 2) 0 then some ⟨(a.p + b.p) / 2, (a.q + b.q) / 2⟩ else none

/-- The table for a cell, true for every plan. -/
def build (K : Kind) (n : Nat) : Plan → Param → Param → Param → Table
  | .stop ls, a₀, a₁, a₂ => bif empty K a₀ a₁ a₂ then .out else .stop ⟨a₀, a₁, a₂, lows K n a₀ a₁ a₂ ls⟩
  | .split ls e l r, a₀, a₁, a₂ =>
    bif empty K a₀ a₁ a₂ then .out else
    let c : Cell := ⟨a₀, a₁, a₂, lows K n a₀ a₁ a₂ ls⟩
    match e with
    | 0 => match middle a₀ a₁ with
      | some m => .split c 0 m (build K n l a₀ m a₂) (build K n r m a₁ a₂)
      | none => .stop c
    | 1 => match middle a₁ a₂ with
      | some m => .split c 1 m (build K n l a₁ m a₀) (build K n r m a₂ a₀)
      | none => .stop c
    | 2 => match middle a₂ a₀ with
      | some m => .split c 2 m (build K n l a₂ m a₁) (build K n r m a₀ a₁)
      | none => .stop c
    | _ => match middle a₀ a₁ with
      | some m => bif decide (a₁ = a₂) then .split c 3 m (build K n l a₀ m m) (build K n r m a₁ a₁) else .stop c
      | none => .stop c

/-- Cells that contain all shapes. -/
def cover : Kind → List (Param × Param × Param)
  | .triangle => [(⟨0, 0⟩, ⟨0, 0x10000⟩, ⟨0x9800, 0x9800⟩)]
  | .corner => [(⟨0, 0⟩, ⟨0x8000, 0x8000⟩, ⟨0x8000, 0x8000⟩), (⟨0x8000, 0x8000⟩, ⟨0x10000, 0x10000⟩, ⟨0x10000, 0x10000⟩)]
  | .gap => [(⟨0, 0⟩, ⟨0x10000, 0x1b400⟩, ⟨0x10000, 0x1c000⟩), (⟨0, 0⟩, ⟨0x10000, 0x1c000⟩, ⟨0x6000, 0x16000⟩), (⟨0, 0⟩, ⟨0x6000, 0x16000⟩, ⟨0, 0x10000⟩)]

/-- The tables for all shapes, one for each cell of `cover`. -/
def tables (K : Kind) (n : Nat) (ps : List Plan) : List Root := go (cover K) ps
where
  go : List (Param × Param × Param) → List Plan → List Root
    | [], _ => []
    | (a₀, a₁, a₂) :: cs, ps => ⟨a₀, a₁, a₂, build K n (ps.headD (.stop [])) a₀ a₁ a₂⟩ :: go cs ps.tail

end Check

end Cores

end Malfatti
