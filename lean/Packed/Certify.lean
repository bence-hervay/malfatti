import Packed.Check
import Checker.Propose
import Checker.Enumerate

/-!
# Proposals for the packed checker

Nothing here has to be trusted or proved: `Packed.checkCore` checks what comes out.
-/

namespace Malfatti

namespace Cores

namespace Packed

open Check Propose

/-- All discs of a shape in one number, if they fit and none is more than `low` below the line `y = 0`. -/
def packed (low : Nat) (d : Discs) : Option Nat := Id.run do
  let mut D := 0
  for i in [0:d.size] do
    let e := get d (d.size - 1 - i)
    let c := e.x * e.x + e.y * e.y
    if e.y + low < e.r + 2 ^ 22 || e.x ≥ 2 ^ 27 || e.y ≥ 2 ^ 25 || e.r ≥ 2 ^ 22 || c < e.r * e.r || c - e.r * e.r ≥ 2 ^ 54 then return none
    D := (D <<< 128) + ((((c - e.r * e.r) <<< 22) + e.r) <<< 52) + (e.y <<< 27) + e.x
  return some (D <<< 384)

def digit (v i : Nat) : Nat := (v >>> (128 * i)) % 2 ^ 128

/-- What the search needs to know about a core and its trees. -/
structure Info where
  K : Kind
  n : Nat
  J : Job
  low : Nat
  /-- the outer nodes of the discs -/
  touch : Array (List Nat)
  inner : List Nat
  leaves : List Nat

deriving instance Inhabited for Coef, Shape

/-- A shape for the search: the discs, the coefficients as integers, and those fields of `Shape` that are needed (`r`, `area`, `sums`). The matrices are only for the kernel. -/
structure Light where
  d : Discs
  /-- for the outer nodes: the coefficients of `x`, `y`, `r`, `s`, `1` -/
  c : Array (Array Int)
  p : Shape
  deriving Inhabited

def light (I : Info) (a : Param) (d : Discs) : Light := Id.run do
  let c := coef I.K a
  let e := fun (v i e : Nat) => (digit v i : Int) - (2 ^ e : Nat)
  let mut r := 0
  let mut sums := #[0, 0, 0]
  let mut area := 0
  for i in [0:d.size] do r := r + ((get d i).r <<< (128 * (i + 3)))
  for i in [0:I.J.k] do
    let x := (get d i).r
    area := area + x * x
    for u in I.touch.getD i [] do sums := sums.modify u (· + x)
  return ⟨d, (Array.range 3).map fun u => #[e c.x u 64, e c.y u 64, e c.r u 64, e c.s u 40, e c.o u 90],
    ⟨c, 0, 0, r, 0, 0, 0, 0, 0, 0, 0, 0, area, pack3 sums[0]! sums[1]! sums[2]!⟩⟩

/-- The entry of the matrix for the outer node `u` of one shape and a disc of another one. -/
def entry (a : Light) (u : Nat) (d : IDisc) : Int :=
  let c := a.c[u]!
  c[0]! * d.x + c[1]! * d.y + c[2]! * d.r + c[3]! * ((d.x * d.x + d.y * d.y : Nat) - (d.r * d.r : Nat) : Int) + c[4]!

/-- Proposals for a cell, if greedy is better. -/
def tryWin (I : Info) (c : Cell) (l₀ l₁ l₂ : Light) : Option Win := Id.run do
  -- a quick look at the corners
  let some b := c.low.head? | return none
  unless b.any fun l => Nat.blt l₀.p.area l.a && Nat.blt l₁.p.area l.b && Nat.blt l₂.p.area l.c do return none
  let k := I.J.k
  let a := #[c.a₀, c.a₁, c.a₂]
  let l := #[l₀, l₁, l₂]
  let N := need I.K c.a₀ c.a₁ c.a₂
  let cs := #[2 ^ 53, max 1 N.c₁, N.c₂]
  let mut gs : Array Three := #[]
  let mut es := #[]
  let mut dots := #[]
  for (u, v) in [(0, 1), (0, 2), (1, 2)] do
    let lu := l[u]!
    let lv := l[v]!
    let mut ε := 0
    unless I.K matches .triangle do
      for i in [0:I.J.m] do
        let t := I.touch.getD i []
        if t.contains 0 || t.contains 2 && I.K matches .gap then ε := max ε (-(sigma (get lu.d i) (get lv.d i))).toNat
    let F := fix I.K N I.low ε a[u]! a[v]!
    let F := #[digit F 0, digit F 1, digit F 2]
    let mut g := #[0, 0, 0]
    for i in [0:I.J.m] do
      for node in I.touch.getD i [] do
        if node = 0 && I.K matches .triangle || node = 1 && I.K matches .gap then continue
        let more := ((F[node]! : Int) - (entry lu node (get lv.d i) + entry lv node (get lu.d i))).toNat
        g := g.modify node (max ((more + cs[node]! - 1) / cs[node]!))
    gs := gs.push ⟨g[0]!, g[1]!, g[2]!⟩
    es := es.push ε
    dots := dots.push ((List.range k).foldl (fun s i => s + (get lu.d i).r * (get lv.d i).r) 0)
  let s : Three := ⟨sum3 gs[0]!, sum3 gs[1]!, sum3 gs[2]!⟩
  let h := s.max / 3 + 1
  let t := fun n => 2 * max (digit l₀.p.sums n) (max (digit l₁.p.sums n) (digit l₂.p.sums n)) + ((List.range k).filter fun i => (I.touch.getD i []).contains n).length * h
  let W : Win := ⟨gs[0]!, gs[1]!, gs[2]!, ⟨es[0]!, es[1]!, es[2]!⟩, h, ⟨t 0, t 1, t 2⟩, []⟩
  -- the same as `coreForm`
  let f : Form := ⟨⟨l₀.p.area, l₁.p.area, l₂.p.area⟩, ⟨2 * dots[0]! + dot3 W.g₀₁ W.t, 2 * dots[1]! + dot3 W.g₀₂ W.t, 2 * dots[2]! + dot3 W.g₁₂ W.t⟩⟩
  unless anyBelow f b do return none
  if I.n = k then return some W
  -- discs in the faces: the largest ones as they are, a bound for the others
  let size := fun i => (get l₀.d i).r + (get l₁.d i).r + (get l₂.d i).r
  let sorted := (I.inner.toArray.qsort fun i j => size i > size j).toList
  let mut more := []
  for (j, b) in (List.range (I.n - k)).zip c.low.tail do
    let mut found := none
    for c' in [0:min (j + 1) sorted.length + 1] do
      if found.isSome then continue
      let rest := I.leaves ++ sorted.drop c'
      let mx := fun (l : Light) => rest.foldl (fun s i => max s (get l.d i).r) 0
      let θ : Three := ⟨mx l₀, mx l₁, mx l₂⟩
      let I' := sorted.take c'
      if anyBelow (discs s h θ l₀.p l₁.p l₂.p I' (f.add (discForm (j + 1 - c') s h θ))) b then found := some (I', θ)
    match found with
    | none => return none
    | some x => more := more ++ [x]
  return some {W with more}

/-- Certificates for all cells of a table. -/
partial def record (I : Info) (src : Param → Discs → Discs → Option Discs) : Table → Light → Light → Light → Option Cert
  | .out, _, _, _ => some .none
  | .stop c, x₀, x₁, x₂ => (tryWin I c x₀ x₁ x₂).map .win
  | .split c e a l r, x₀, x₁, x₂ => (tryWin I c x₀ x₁ x₂).map .win <|> do
    let kids := fun (u v : Light) (f : Light → Option Cert × Option Cert) => do
      let d ← src a u.d v.d
      let D ← packed I.low d
      let x := f (light I a d)
      return .cut D (← x.1) (← x.2)
    match e with
    | 0 => kids x₀ x₁ fun x => (record I src l x₀ x x₂, record I src r x x₁ x₂)
    | 1 => kids x₁ x₂ fun x => (record I src l x₁ x x₀, record I src r x x₂ x₀)
    | 2 => kids x₂ x₀ fun x => (record I src l x₂ x x₁, record I src r x x₀ x₁)
    | _ => kids x₀ x₁ fun x => (record I src l x₀ x x, record I src r x x₁ x₁)

/-- The numbers of won and of cut cells. -/
def Cert.count : Cert → Nat × Nat
  | .none => (0, 0)
  | .win _ => (1, 0)
  | .cut _ l r => let a := l.count; let b := r.count; (a.1 + b.1, a.2 + b.2 + 1)

/-- The tables for cores with `k` discs. -/
def rootsFor (k : Nat) (rs : List Check.Root) : List Root := rs.map (root k)

/-- A certificate for the core `L`. If it fails, the trees may be too small somewhere, and it is tried again with trees that are good for more shapes. -/
def certify (K : Kind) (n low : Nat) (rs : List Check.Root) (rk : List Root) (L : Leaf) : Option Proof :=
  let st := steps L.k L.faces.toArray K
  let corners := rs.flatMap fun r => [r.a₀, r.a₁, r.a₂]
  let tryLow := fun (F : Fills) (low : Nat) => show Option Proof from do
    let D : Data := ⟨L.k, L.faces.toArray, flat L.faces, st, F.nodes⟩
    let T := trees L F
    let m := L.k + F.nodes.size
    let J := Check.job L T m
    let I : Info := ⟨K, n, job L T m, low, J.touch, J.inner, J.leaves⟩
    let b ← (rk.zip (begins K D rs J)).mapM fun (r, b) => do
      let c ← record I (fun a d d' => (source K D J () a d d').map (·.1)) r.table (light I r.a₀ b.d₀) (light I r.a₁ b.d₁) (light I r.a₂ b.d₂)
      return (⟨← packed low b.d₀, ← packed low b.d₁, ← packed low b.d₂, c⟩ : Start)
    return ⟨T, m, low, b⟩
  -- a few discs in the gaps are farther below the line
  let try' := fun (F : Fills) => [low, low + low / 8, 2 * low].firstM (tryLow F)
  let F := fills K n L st corners.eraseDups (noFills n L)
  try' F <|> [3, 6, 9].firstM fun f => try' (fills K n L st (rs.flatMap fun r => shapes f r.table).eraseDups F)

end Packed

end Cores

end Malfatti
