import Checker.Check
import Checker.Enumerate

/-!
# The checker for the kernel

The same method as in `Check`, made for the kernel of Lean. There a step costs the same for small and for large numbers, so all discs of a shape are in *one* number, with 128 bits for every disc, and one
multiplication or subtraction works on all of them.

**One form for all contacts.** A disc is the vector `(x, y, r, s, 1)` with `s = x² + y² - r²`. Two discs overlap or touch if `2 x x' + 2 y y' + 2 r r' - s - s' ≥ 0`, which is linear in each of them. That a disc
reaches an outer node is a linear condition as well, with coefficients that depend on the shape. So the contacts of a shape are entries of one matrix: the columns are the outer nodes `0, 1, 2` and the discs
`3, …, m + 2`, the rows are the discs. The matrix is a sum of five products of a column number and a row number; the digit at the place `u + (m + 4) v` is the entry for `u` and `v`.

**Tests.** With `2¹²⁷` added to every digit, an entry is `≥ 0` if the highest bit of its digit is set. One `land` looks at all contacts.

**Between the corners** of a cell every condition is a quadratic form in the weights `w`. For the products `w_k w_l` the same matrix is used, with the outer nodes for one corner and the discs of the other one, and
back. How much the discs have to grow is a proposal, one number for every outer node and pair of corners.
-/

namespace Malfatti

namespace Cores

namespace Packed

open Check (Three)

/-! ### Arithmetic

The kernel knows `Nat.add` and so on, but has to unfold `+` every time. So in this file `+`, `-`, `*`, `/`, `%`, `^` are the functions themselves, and numbers are plain literals. For the same reason the
functions on lists are given by recursors; `implemented_by` is only for the compiled code that looks for proposals. -/

local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:75 (priority := high) " ^ " => Nat.pow
local infixl:60 (priority := high) " &&& " => Nat.land
local infixl:55 (priority := high) " ||| " => Nat.lor
local macro:max "#" n:num : term => `(nat_lit $n)

/-- `2¹²⁸ - 1`, a digit with all bits -/
def full : Nat := #0xffffffffffffffffffffffffffffffff

/-- `2¹²⁷`, the highest bit of a digit -/
def top : Nat := #0x80000000000000000000000000000000

/-- `2¹²⁸` -/
def base : Nat := #0x100000000000000000000000000000000

def max2 (a b : Nat) : Nat := bif Nat.ble a b then b else a

def min2 (a b : Nat) : Nat := bif Nat.ble a b then a else b

def max3 (a b c : Nat) : Nat := max2 a (max2 b c)

def min3 (a b c : Nat) : Nat := min2 a (min2 b c)

/-- `(a - b)²` -/
def gap (a b : Nat) : Nat := a * a + b * b - #2 * a * b

/-! ### Numbers with digits -/

/-- `Σ_{i < n} 2^(s i)` -/
def rep (s n : Nat) : Nat := (#2 ^ (s * n) - #1) / (#2 ^ s - #1)

/-- Three numbers as digits, for the outer nodes. -/
def pack3 (a b c : Nat) : Nat := a + base * (b + base * c)

/-- The digits `a` for the outer nodes. -/
def nodes (a : Nat) : Nat := #0x10000000000000000000000000000000100000000000000000000000000000001 * a

/-- The digits `a` in the columns of the discs. -/
def cols (m a : Nat) : Nat := rep #128 m * #2 ^ #384 * a

/-- The digits `a` in the rows of the discs. -/
def rows (m a : Nat) : Nat := rep (#128 * (m + #4)) m * #2 ^ (#384 * (m + #4)) * a

/-- The digits `a` on the diagonal, for the first `k` discs. -/
def diag (m k a : Nat) : Nat := rep (#128 * (m + #5)) k * #2 ^ (#384 * (m + #5)) * a

/-- The digits `v` of the columns as digits for the rows, if they have only the bits of `lim`. -/
def toRows (m lim v : Nat) : Nat := v * rep (#128 * (m + #3)) (m + #3) &&& rows m lim

/-- The digits `2¹²⁷` for the matrix. -/
def off (m : Nat) : Nat := rep #128 ((m + #4) * (m + #4)) * top

/-- The sum of all digits, that are at multiples of `s`. -/
def total (s v : Nat) : Nat := v % (#2 ^ s - #1)

/-- All digits in the mask have their highest bit. -/
def test (v mask : Nat) : Bool := Nat.beq (v &&& mask) mask

/-! ### The contacts -/

/-- The bits for the contact of the node `u` with the disc `v`: the highest bit of the digit for `u` and `v`, and two bits that say that there are contacts for the node `u` and for the disc `v`. -/
def contact (m u v : Nat) : Nat := #2 ^ (#128 * (u + (m + #4) * v) + #127) ||| (#2 ^ (#128 * u + #1) ||| #2 ^ (#128 * v + #2))

/-- All bits that can be there. -/
def allowed (m : Nat) : Nat := rows m (rep #128 (m + #3) * top) ||| (rep #128 (m + #3) * #2 ||| cols m #4)

def edgesC (m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: l => edgesC m l ||| contact m e.1 e.2

/-- The edges of a core. -/
@[implemented_by edgesC] def edges (m : Nat) (l : List (Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) #0 (fun e _ s => Prod.rec (motive := fun _ => Nat) (fun u v => s ||| contact m u v) e) l

/-- The contacts of the discs in a face `p, q, s`. -/
def tree (m : Nat) : Check.Tree → Nat → Nat → Nat → Nat
  | .leaf i, p, q, s => contact m p (i + #3) ||| (contact m q (i + #3) ||| contact m s (i + #3))
  | .node i a b c, p, q, s =>
    (contact m p (i + #3) ||| (contact m q (i + #3) ||| contact m s (i + #3))) ||| (tree m a p q (i + #3) ||| (tree m b q s (i + #3) ||| tree m c s p (i + #3)))

/-- All faces. -/
def faces (m : Nat) : List (Nat × Nat × Nat) → List Check.Tree → Nat
  | t :: l, T :: F => tree m T t.1 t.2.1 t.2.2 ||| faces m l F
  | _, _ => #0

/-- The highest bit of the digit for the disc `i`. -/
def disc (i : Nat) : Nat := #2 ^ (#128 * (i + #3) + #127)

/-- The discs that are used again and again. -/
def often : Check.Tree → Nat
  | .leaf i => disc i
  | .node _ a b c => often a ||| (often b ||| often c)

/-- The discs that are used once. `f` is `lor` or `add`; both give the same if no disc is there twice. -/
def once (f : Nat → Nat → Nat) : Check.Tree → Nat
  | .leaf _ => #0
  | .node i a b c => f (disc i) (f (once f a) (f (once f b) (once f c)))

/-- `f` applied to the numbers `g x`. -/
def fold {α : Type} (f : Nat → Nat → Nat) (g : α → Nat) : List α → Nat
  | [] => #0
  | t :: l => f (g t) (fold f g l)

/-- A core with trees for its faces, `m` discs altogether. The contacts are the highest bits of the digits of the matrix. -/
structure Job where
  k : Nat
  m : Nat
  /-- the contacts of the core -/
  core : Nat
  /-- all contacts -/
  all : Nat
  often : Nat
  once : Nat

def job (L : Leaf) (F : List Check.Tree) (m : Nat) : Job :=
  let c := edges m L.edges
  let o := rows m (rep #128 (m + #3) * top)
  ⟨L.k, m, c &&& o, (c ||| faces m L.faces F) &&& o, fold Nat.lor often F, fold Nat.lor (once Nat.lor) F⟩

/-- A bit for a face. -/
def faceBit (t : Nat × Nat × Nat) : Nat := #2 ^ (#32 * (#32 * t.1 + t.2.1) + t.2.2)

/-- One tree for every face, all faces and all discs in the trees are different, and the discs of the core have no contacts in the trees. -/
def treesOK (L : Leaf) (F : List Check.Tree) (m : Nat) : Bool :=
  Nat.beq ((job L F m).all % #2 ^ (#128 * (m + #4) * (L.k + #3))) (job L F m).core && (Nat.beq F.length L.faces.length &&
    (Nat.beq (fold Nat.lor faceBit L.faces) (fold Nat.add faceBit L.faces) && Nat.beq (fold Nat.lor (once Nat.lor) F) (fold Nat.add (once Nat.add) F)))

/-- The core and the trees make sense. -/
def fits (L : Leaf) (F : List Check.Tree) (m : Nat) : Bool :=
  let c := edges m L.edges ||| faces m L.faces F
  Nat.ble L.k m && (Nat.beq (c &&& allowed m) c && (match F with | [] => true | _ :: _ => treesOK L F m))

/-- The contacts with outer nodes. -/
def outer (m c : Nat) : Nat := c &&& rows m (nodes top)

/-! ### One shape -/

/-- Coefficients of the conditions for the three outer nodes, as digits. They can be negative, so `2⁶⁴` is added for `x`, `y`, `r`, and `2⁴⁰` for `s`, and `2⁹⁰` for `1`. -/
structure Coef where
  x : Nat
  y : Nat
  r : Nat
  s : Nat
  o : Nat

/-- For a triangle: `y - r ≤ 4`, then `q² z ≤ 2 q x + u` and `p² z + 2 p x ≤ u`, see `Check.reachRight` and `Check.reachLeft`. -/
def coefT (a : Param) : Coef :=
  let P := a.p * a.p
  let Q := a.q * a.q
  ⟨pack3 #0x10000000000000000 (#0x10000000000000000 + #0x20000 * a.q) (#0x10000000000000000 - #0x20000 * a.p),
   pack3 #0xffffffffffffffff (#0x10000000100000000 - Q) (#0x10000000100000000 - P),
   pack3 #0x10000000000000001 (#0x10000000100000000 + Q) (#0x10000000100000000 + P),
   pack3 #0x10000000000 #0x10000000000 #0x10000000000,
   pack3 #0x40000000000000000400000 (#0x3ffffffffa0000000000000 + #0x400000 * Q - #0x80000000000 * a.q) (#0x3ffffffffa0000000000000 + #0x400000 * P + #0x80000000000 * a.p)⟩

/-- For a corner region: the disc at the bottom, `Check.reachBottom`, and the two sides. -/
def coefC (a : Param) : Coef :=
  let P := a.p * a.p
  let Q := a.q * a.q
  ⟨pack3 (#0x10000000000000000 + #0x8000000 * P) (#0x10000000000000000 + #0x20000 * a.q) (#0x10000000000000000 - #0x20000 * a.p),
   pack3 (#0xffe0000000000000 + #0x800000 * P) (#0x10000000100000000 - Q) (#0x10000000100000000 - P),
   pack3 #0x10020000000000000 (#0x10000000100000000 + Q) (#0x10000000100000000 + P),
   pack3 (#0x10000000000 - P) #0x10000000000 #0x10000000000,
   pack3 (#0x40008000000000000000000 - #0x10100000000000 * P) (#0x3ffffffffa0000000000000 + #0x400000 * Q - #0x80000000000 * a.q)
    (#0x3ffffffffa0000000000000 + #0x400000 * P + #0x80000000000 * a.p)⟩

/-- For a gap: the disc at the bottom with curvature `k`, the unit disc, and the third node, `Check.reachThird`, with `κ = s² - k`. -/
def coefG (a : Param) : Coef :=
  let k := #0x10000 * a.p
  let S := a.q * a.q
  ⟨pack3 (#0x10000000000000000 + #0x8000000 * k) #0x10000000008000000 (#0x10000000000000000 + #0x8000000 * S - (#0x8000000 * k + #0x4000000000 * a.q)),
   pack3 (#0xffe0000000000000 + #0x800000 * k) #0x10000000000a00000 (#0x10020000000000000 + #0x800000 * S - #0xa00000 * k),
   pack3 #0x10020000000000000 #0x10000000000200000 (#0x10020000000000000 + #0x200000 * k),
   pack3 (#0x10000000000 - k) #0xffffffffff (#0x10000000000 + k - S),
   pack3 (#0x40008000000000000000000 - #0x10100000000000 * k) #0x3ffffffffefe80000000000
    (#0x3fff4000000000000000000 + #0x10180000000000 * k + #0x10000000000000000 * a.q - #0x10100000000000 * S)⟩

def coef : Kind → Param → Coef
  | .triangle => coefT
  | .corner => coefC
  | .gap => coefG

/-- All discs of a shape. The digits: `x < 2²⁷`, `y < 2²⁵`, `r < 2²²`, `s < 2⁵⁴`, from the lowest bit on. -/
structure Shape where
  c : Coef
  /-- in the columns -/
  x : Nat
  y : Nat
  r : Nat
  s : Nat
  /-- in the rows -/
  x' : Nat
  y' : Nat
  r' : Nat
  s' : Nat
  /-- what is added to the matrix by the numbers added to the coefficients -/
  base : Nat
  /-- the products `x_u x_v + y_u y_v` and `r_u r_v` -/
  dots : Nat
  rads : Nat
  /-- the sum of all `r²` for the core -/
  area : Nat
  /-- the sums of the radii at the outer nodes, for the core -/
  sums : Nat

/-- What is added to the matrix by the numbers added to the coefficients, for the coordinates in the rows. -/
def added (m x y r s : Nat) : Nat := nodes (#0x10000000000000000 * (x + y + r) + #0x10000000000 * s + rows m #0x40000000000000000000000)

/-- One number for all discs, 128 bits for each of them. -/
def shape (K : Kind) (J : Job) (a : Param) (D : Nat) : Shape :=
  let m := J.m
  let x := D &&& cols m #0x7ffffff
  let y := Nat.shiftRight D #27 &&& cols m #0x1ffffff
  let r := Nat.shiftRight D #52 &&& cols m #0x3fffff
  let s := Nat.shiftRight D #74 &&& cols m #0x3fffffffffffff
  let x' := toRows m #0x7ffffff x
  let y' := toRows m #0x1ffffff y
  let r' := toRows m #0x3fffff r
  let s' := toRows m #0x3fffffffffffff s
  let R := r * r'
  { c := coef K a, x, y, r, s, x', y', r', s'
    base := added m x' y' r' s'
    dots := x * x' + y * y'
    rads := R
    area := total (#128 * (m + #5)) (R &&& diag m J.k full)
    sums := total (#128 * (m + #4)) (nodes r' &&& Nat.shiftRight (outer m J.core) #127 * full) }

/-- The part of the matrix for the coefficients `c` and the discs `d`. -/
def half (c : Coef) (d : Shape) : Nat := c.x * d.x' + c.y * d.y' + c.r * d.r' + c.s * d.s'

/-- All checks for a shape. No disc is more than `low` below the line `y = 0`. -/
def ok (J : Job) (low : Nat) (a : Param) (d : Shape) : Bool :=
  let m := J.m
  let S := d.s * rows m #1
  Nat.ble a.p #0x20000 && (Nat.ble a.q #0x20000 &&
  -- `s = x² + y² - r²`
  (Nat.beq (d.dots &&& diag m m full) (S + d.rads &&& diag m m full) &&
  (test (cols m top + (d.y + cols m low) - (d.r + cols m #0x400000)) (cols m top) &&
  -- all contacts
  test (off m + (#2 * (d.dots + d.rads) + half d.c d + rows m d.c.o) - (cols m #1 * d.s' + S + d.base)) J.all)))

/-! ### One cell -/

/-- Proposals for a cell. -/
structure Win where
  /-- growth for the pairs `01`, `02`, `12` of corners, at the three outer nodes; units `2⁻²⁰` -/
  g₀₁ : Three
  g₀₂ : Three
  g₁₂ : Three
  /-- `|Δc|² - (Δr)²` is at least `-ε` for the discs at the curved nodes; units `2⁻⁴⁰` -/
  ε : Three
  /-- a number not smaller than a third of the growth of a disc -/
  h : Nat
  /-- numbers not smaller than `2 Σ r + h` for the discs at the outer nodes `0`, `1`, `2` -/
  t : Three
  /-- For `1, 2, …` discs in the faces: some of the inner discs, and a radius for all others -/
  more : List (List Nat × Three)

def sum3 (x : Three) : Nat := x.a + (x.b + x.c)

/-- What every pair of corners needs: coefficients for the growth at the nodes, and curvatures. -/
structure Need where
  c₁ : Nat
  c₂ : Nat
  κ₀ : Nat
  κ₂ : Nat

/-- `2³²` plus the square of the smallest number. -/
def least (a b c : Nat) : Nat := let q := min3 a b c; #0x100000000 + q * q

def need : Kind → Param → Param → Param → Need
  | .triangle, a₀, a₁, a₂ => ⟨least a₀.q a₁.q a₂.q, least a₀.p a₁.p a₂.p, #0, #0⟩
  | .corner, a₀, a₁, a₂ => ⟨least a₀.q a₁.q a₂.q, least a₀.p a₁.p a₂.p, (let p := max3 a₀.p a₁.p a₂.p; p * p), #0⟩
  | .gap, a₀, a₁, a₂ => ⟨#0, #0x20000000000000, #0x10000 * max3 a₀.p a₁.p a₂.p, max3 (a₀.q * a₀.q - #0x10000 * a₀.p) (a₁.q * a₁.q - #0x10000 * a₁.p) (a₂.q * a₂.q - #0x10000 * a₂.p)⟩

/-- The correction terms at the nodes. -/
def fix (K : Kind) (N : Need) (low ε : Nat) (a b : Param) : Nat :=
  match K with
  | .triangle => pack3 #0 (low * gap a.q b.q) (low * gap a.p b.p)
  | .corner => pack3 (#0x800000 * (low * gap a.p b.p) + N.κ₀ * ε) (low * gap a.q b.q) (low * gap a.p b.p)
  | .gap => pack3 (N.κ₀ * ε) #0 (#0x800000 * (low * gap a.q b.q) + N.κ₂ * ε)

/-- Growth `g` for one pair of corners, at all outer nodes. -/
def pairOK (K : Kind) (J : Job) (N : Need) (low ε : Nat) (g : Three) (a b : Param) (d e : Shape) : Bool :=
  test (off J.m + (half d.c e + half e.c d + rows J.m (d.c.o + e.c.o + pack3 (#0x20000000000000 * g.a) (N.c₁ * g.b) (N.c₂ * g.c))) - (rows J.m (fix K N low ε a b) + (d.base + e.base))) (outer J.m J.all)

/-- The discs at the curved nodes, as bits in the first column. -/
def curved (K : Kind) (c : Nat) : Nat :=
  match K with
  | .gap => c ||| Nat.shiftRight c #256
  | _ => c

/-- `|Δc|² - (Δr)² ≥ -ε` for the discs at the curved nodes. -/
def apart (K : Kind) (J : Job) (ε : Nat) (d e : Shape) : Bool :=
  match K with
  | .triangle => true
  | _ =>
    let m := J.m
    test (off m + (rows m #1 * (d.s + e.s) + #2 * (d.r * e.r') + diag m m ε) - #2 * (d.x * e.x' + d.y * e.y')) ((curved K (outer m J.all) &&& rows m top) * rep #128 (m + #3) &&& diag m m top)

/-- A quadratic form in the weights: `sq_k` for `w_k²`, `mid_kl` for `w_k w_l`. -/
structure Form where
  sq : Three
  mid : Three

def add3 (x y : Three) : Three := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩

/-- `Σ r r'` for the core at two corners. -/
def dot (J : Job) (d e : Shape) : Nat := total (#128 * (J.m + #5)) (d.r * e.r' &&& diag J.m J.k full)

def dot3 (g t : Three) : Nat := g.a * t.a + (g.b * t.b + g.c * t.c)

/-- The areas of the discs of the core, all divided by `π`. -/
def coreForm (J : Job) (W : Win) (d₀ d₁ d₂ : Shape) : Form :=
  ⟨⟨d₀.area, d₁.area, d₂.area⟩, ⟨#2 * dot J d₀ d₁ + dot3 W.g₀₁ W.t, #2 * dot J d₀ d₂ + dot3 W.g₀₂ W.t, #2 * dot J d₁ d₂ + dot3 W.g₁₂ W.t⟩⟩

/-- The area of `c` discs with radii `v` at the corners, with growth `g`. -/
def discForm (c : Nat) (g : Three) (h : Nat) (v : Three) : Form :=
  let t := #2 * max3 v.a v.b v.c + h
  ⟨⟨c * (v.a * v.a), c * (v.b * v.b), c * (v.c * v.c)⟩, ⟨c * (#2 * (v.a * v.b) + g.a * t), c * (#2 * (v.a * v.c) + g.b * t), c * (#2 * (v.b * v.c) + g.c * t)⟩⟩

def Form.add (f g : Form) : Form := ⟨add3 f.sq g.sq, add3 f.mid g.mid⟩

/-- The form is smaller than the mean of `l`. -/
def below (f : Form) (l : Three) : Bool :=
  let s₀ := l.a - f.sq.a
  let s₁ := l.b - f.sq.b
  let s₂ := l.c - f.sq.c
  Nat.blt #0 s₀ && (Nat.blt #0 s₁ && (Nat.blt #0 s₂ &&
  ((Nat.ble f.mid.a (l.a + l.b) && (Nat.ble f.mid.b (l.a + l.c) && Nat.ble f.mid.c (l.b + l.c))) ||
    (let u := #3 * min3 s₀ s₁ s₂
    Nat.blt f.mid.a (f.sq.a + f.sq.b + u) && (Nat.blt f.mid.b (f.sq.a + f.sq.c + u) && Nat.blt f.mid.c (f.sq.b + f.sq.c + u))))))

def anyBelow (f : Form) : List Three → Bool
  | [] => false
  | l :: t => below f l || anyBelow f t

def radius (d : Shape) (i : Nat) : Nat := Nat.shiftRight d.r (#128 * (i + #3)) % base

/-- Adds the areas of the discs `I`, with radii at least `θ`. -/
def discs (g : Three) (h : Nat) (θ : Three) (d₀ d₁ d₂ : Shape) : List Nat → Form → Form
  | [], f => f
  | i :: I, f => discs g h θ d₀ d₁ d₂ I (f.add (discForm #1 g h ⟨max2 θ.a (radius d₀ i), max2 θ.b (radius d₁ i), max2 θ.c (radius d₂ i)⟩))

/-- All discs in the mask have a radius of at most `θ`. -/
def upTo (m θ : Nat) (d : Shape) (mask : Nat) : Bool := test (cols m top + cols m θ - d.r) mask

/-- Greedy is better with `j + 1, j + 2, …` discs in the faces. `low`: the bounds for greedy with `k + j + 1, …` discs. -/
def moreOK (J : Job) (g : Three) (h : Nat) (f : Form) (d₀ d₁ d₂ : Shape) : Nat → List (List Nat × Three) → List (List Three) → Bool
  | _, [], [] => true
  | j, (I, θ) :: l, b :: low =>
    -- the discs with radii of at most `θ`
    (let rest := J.often ||| Nat.xor J.once (fold Nat.xor disc I)
    Nat.blt #0 J.often && (Nat.ble (sum3 θ) #0x1000000000000000 && (Nat.ble I.length (j + #1) &&
      (upTo J.m θ.a d₀ rest && (upTo J.m θ.b d₁ rest && (upTo J.m θ.c d₂ rest &&
        anyBelow (discs g h θ d₀ d₁ d₂ I (f.add (discForm (j + #1 - I.length) g h θ))) b)))))) && moreOK J g h f d₀ d₁ d₂ (j + #1) l low
  | _, _, _ => false

/-- A cell: the corners, and the bounds for greedy with `k, k + 1, …, n` discs. -/
structure Cell where
  a₀ : Param
  a₁ : Param
  a₂ : Param
  low : List (List Three)

/-- `t` is large enough for the radii of the discs at the outer nodes. -/
def sumsOK (J : Job) (h : Nat) (t : Three) (d₀ d₁ d₂ : Shape) : Bool :=
  let T := nodes top + pack3 t.a t.b t.c - total (#128 * (J.m + #4)) (Nat.shiftRight (outer J.m J.core) #127) * h
  test (T - #2 * d₀.sums) (nodes top) && (test (T - #2 * d₁.sums) (nodes top) && test (T - #2 * d₂.sums) (nodes top))

/-- Greedy is better in the cell for all numbers of discs from `k` to `n`. -/
def win (K : Kind) (J : Job) (low : Nat) (c : Cell) (W : Win) (d₀ d₁ d₂ : Shape) : Bool :=
  match c.low with
  | [] => false
  | b :: rest =>
    let f := coreForm J W d₀ d₁ d₂
    let N := need K c.a₀ c.a₁ c.a₂
    let g : Three := ⟨sum3 W.g₀₁, sum3 W.g₀₂, sum3 W.g₁₂⟩
    anyBelow f b && (Nat.ble (W.h + (sum3 W.ε + sum3 W.t)) #0x1000000000000000 && (Nat.ble (max3 g.a g.b g.c) (#3 * W.h) &&
    (sumsOK J W.h W.t d₀ d₁ d₂ &&
    (pairOK K J N low W.ε.a W.g₀₁ c.a₀ c.a₁ d₀ d₁ && (pairOK K J N low W.ε.b W.g₀₂ c.a₀ c.a₂ d₀ d₂ && (pairOK K J N low W.ε.c W.g₁₂ c.a₁ c.a₂ d₁ d₂ &&
    (apart K J W.ε.a d₀ d₁ && (apart K J W.ε.b d₀ d₂ && (apart K J W.ε.c d₁ d₂ &&
    moreOK J g W.h f d₀ d₁ d₂ #0 W.more rest)))))))))

/-! ### All cells -/

/-- `Check.Table`, for cores with `k` discs. -/
inductive Table
  | out
  | stop (c : Cell)
  | split (c : Cell) (e : Nat) (a : Param) (l r : Table)

def cell (k : Nat) (c : Check.Cell) : Cell := ⟨c.a₀, c.a₁, c.a₂, c.low.toList.drop k⟩

def table (k : Nat) : Check.Table → Table
  | .out => .out
  | .stop c => .stop (cell k c)
  | .split c e a l r => .split (cell k c) e a (table k l) (table k r)

/-- The proposals for a table. -/
inductive Cert
  | none
  | win (W : Win)
  | cut (D : Nat) (l r : Cert)

def walk (sh : Param → Nat → Shape) (ok : Param → Shape → Bool) (win : Cell → Win → Shape → Shape → Shape → Bool) : Table → Cert → Shape → Shape → Shape → Bool
  | .out, _, _, _, _ => true
  | .stop c, .win W, d₀, d₁, d₂ => win c W d₀ d₁ d₂
  | .split c _ _ _ _, .win W, d₀, d₁, d₂ => win c W d₀ d₁ d₂
  | .split _ e a l r, .cut D s s', d₀, d₁, d₂ =>
    ok a (sh a D) &&
    match e with
    | 0 => walk sh ok win l s d₀ (sh a D) d₂ && walk sh ok win r s' (sh a D) d₁ d₂
    | 1 => walk sh ok win l s d₁ (sh a D) d₀ && walk sh ok win r s' (sh a D) d₂ d₀
    | 2 => walk sh ok win l s d₂ (sh a D) d₁ && walk sh ok win r s' (sh a D) d₀ d₁
    | _ => walk sh ok win l s d₀ (sh a D) (sh a D) && walk sh ok win r s' (sh a D) d₁ d₁
  | _, _, _, _, _ => false

structure Start where
  D₀ : Nat
  D₁ : Nat
  D₂ : Nat
  s : Cert

structure Root where
  a₀ : Param
  a₁ : Param
  a₂ : Param
  table : Table

def root (k : Nat) (r : Check.Root) : Root := ⟨r.a₀, r.a₁, r.a₂, table k r.table⟩

/-! Lemmas to build a table from its parts, so that the kernel can forget one part before it computes the next one. -/

theorem split_table {t x y l r : Table} {c : Cell} {e : Nat} {m : Param} (h : t = .split c e m x y) (hl : x = l) (hr : y = r) : t = .split c e m l r := by subst hl hr; exact h

theorem cons_root {a₀ a₁ a₂ : Param} {t t' : Table} {l l' : List Root} (h : t = t') (hl : l = l') : (⟨a₀, a₁, a₂, t⟩ :: l : List Root) = ⟨a₀, a₁, a₂, t'⟩ :: l' := by subst h hl; rfl

/-- The same tables for cores with `j` more discs. -/
def Table.later (j : Nat) : Table → Table
  | .out => .out
  | .stop c => .stop {c with low := c.low.drop j}
  | .split c e a l r => .split {c with low := c.low.drop j} e a (l.later j) (r.later j)

def Root.later (j : Nat) (r : Root) : Root := {r with table := r.table.later j}

theorem table_later (k j : Nat) : ∀ t : Check.Table, (table k t).later j = table (k + j) t
  | .out => rfl
  | .stop c => by simp [table, Table.later, cell, List.drop_drop]
  | .split c e a l r => by simp [table, Table.later, cell, List.drop_drop, table_later k j l, table_later k j r]

theorem tables_later {rs : List Check.Root} {R R' : List Root} {k : Nat} (j : Nat) (h : rs.map (root k) = R) (h' : R.map (Root.later j) = R') : rs.map (root (k + j)) = R' := by
  subst h; subst h'
  rw [List.map_map]
  exact List.map_congr_left fun r _ => by simp [Root.later, root, table_later]

def walkRoots (sh : Param → Nat → Shape) (ok : Param → Shape → Bool) (win : Cell → Win → Shape → Shape → Shape → Bool) : List Root → List Start → Bool
  | [], _ => true
  | _ :: _, [] => false
  | r :: rs, b :: bs =>
    ok r.a₀ (sh r.a₀ b.D₀) && (ok r.a₁ (sh r.a₁ b.D₁) && (ok r.a₂ (sh r.a₂ b.D₂) &&
      (walk sh ok win r.table b.s (sh r.a₀ b.D₀) (sh r.a₁ b.D₁) (sh r.a₂ b.D₂) && walkRoots sh ok win rs bs)))

/-- The proposals for a core: trees for the faces, the number of discs, `low`, and discs and growth for the cells. -/
structure Proof where
  F : List Check.Tree
  m : Nat
  low : Nat
  starts : List Start

/-- Greedy wins against the core `L`, for all shapes and all numbers of discs in the tables. -/
def checkCore (K : Kind) (roots : List Root) (L : Leaf) (P : Proof) : Bool :=
  let J := job L P.F P.m
  fits L P.F P.m && (Nat.ble P.low #0x1000000 && (Nat.ble P.m #0x400 && walkRoots (shape K J) (ok J P.low) (win K J P.low) roots P.starts))

/-- There is a certificate for the core `L`. -/
def Beaten (K : Kind) (roots : List Root) (L : Leaf) : Prop := ∃ P, checkCore K roots L P = true

/-- There are certificates for all cores in the list. -/
def AllBeaten (K : Kind) (roots : List Root) (l : List Leaf) : Prop := ∀ L ∈ l, Beaten K roots L

theorem AllBeaten.nil (K : Kind) (roots : List Root) : AllBeaten K roots [] := fun _ h => nomatch h

theorem AllBeaten.cons {K : Kind} {roots : List Root} {L : Leaf} {l : List Leaf} (h : Beaten K roots L) (hl : AllBeaten K roots l) : AllBeaten K roots (L :: l)
  | _, .head _ => h
  | _, .tail _ h' => hl _ h'

/-- The same for the cores that begin with one of the states in the list, after `d` steps of the search. -/
def StatesBeaten (K : Kind) (roots : List Root) (k d : Nat) (l : List State) : Prop := ∀ s ∈ l, AllBeaten K roots (finish k d s)

theorem StatesBeaten.nil (K : Kind) (roots : List Root) (k d : Nat) : StatesBeaten K roots k d [] := fun _ h => nomatch h

theorem StatesBeaten.cons {K : Kind} {roots : List Root} {k d : Nat} {s : State} {l : List State} (h : AllBeaten K roots (finish k d s)) (hl : StatesBeaten K roots k d l) : StatesBeaten K roots k d (s :: l)
  | _, .head _ => h
  | _, .tail _ h' => hl _ h'

end Packed

end Cores

end Malfatti
