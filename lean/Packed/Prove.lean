import Packed.Certify
import Packed.Parts
import Lean

/-!
# Theorems from certificates

Programs that add theorems to Lean, for the files in `N<n>/`. Every theorem is an evaluation by the kernel, `Eq.refl`; nothing here has to be trusted.

* `addTables`: the tables of a region, as literals, and that they are what `Check.tables` computes;
* `addStates`: the states of the search for cores after `d` steps;
* `addCores`: all cores that begin with some of the states lose, one theorem for each core with its certificate (large cores in parts, with the lemmas in `Parts.lean`).
-/

namespace Malfatti

namespace Cores

namespace Packed

open Check Propose Lean

/-! ### Expressions; numbers are plain literals -/

section
local instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
deriving instance Inhabited for Leaf, State
deriving instance ToExpr for Kind
deriving instance ToExpr for Param
deriving instance ToExpr for Three
deriving instance ToExpr for Cell
deriving instance ToExpr for Table
deriving instance ToExpr for Root
deriving instance ToExpr for Label
deriving instance ToExpr for Plan
deriving instance ToExpr for Leaf
deriving instance ToExpr for State
deriving instance ToExpr for Tree
deriving instance ToExpr for Win
deriving instance ToExpr for Cert
deriving instance ToExpr for Start
deriving instance ToExpr for Proof

/-! ### Tables -/

def letter : Kind → String | .triangle => "T" | .corner => "C" | .gap => "G"

/-- Keeps only some of the lists of discs. -/
def pick' (I : List Nat) : Plan → Plan
  | .stop ls => .stop (I.filterMap (ls[·]?))
  | .split ls e l r => .split (I.filterMap (ls[·]?)) e (pick' I l) (pick' I r)

/-- The lists of `Propose.labels` that are used: the greedy packings for the middles of the edges of a cell, and of the cell itself. With all ten lists there are only a few percent fewer cells, but the tables take three
times as long. -/
def lists : Kind → List Nat
  | .triangle => [0, 4, 5, 6]
  | .corner => [0, 1, 2, 3, 4]
  | .gap => [4, 5, 6]

/-- Cuts a plan where the mask says `0`; the mask is read from left to right, first a cell, then its halves. -/
def prune : Plan → List Char → Plan × List Char
  | .split ls e l r, '1' :: m =>
    let (l, m) := prune l m
    let (r, m) := prune r m
    (.split ls e l r, m)
  | .split ls _ _ _, _ :: m => (.stop ls, m)
  | .stop ls, m => (.stop ls, m)
  | .split ls _ _ _, [] => (.stop ls, [])

/-- The plans for a region: cells are cut `depth` times, or where the mask says so. -/
def plans (K : Kind) (n depth : Nat) (mask : String) : List Plan :=
  let ps := (cover K).map fun (a, b, c) => pick' (lists K) (plan K n depth a b c)
  if mask = "" then ps else (ps.foldl (fun (s : List Plan × List Char) p => let (p, m) := prune p s.2; (p :: s.1, m)) ([], mask.toList)).1.reverse

/-- The cells that are cut by some of the certificates. -/
inductive Used
  | no
  | cut (l r : Used)
  deriving Inhabited

def Used.add : Used → Cert → Used
  | .no, .cut _ l r => .cut (Used.no.add l) (Used.no.add r)
  | .cut l r, .cut _ l' r' => .cut (l.add l') (r.add r')
  | u, _ => u

def Used.write (u : Used) : Plan → List Char → List Char
  | .split _ _ l r, m => match u with
    | .no => '0' :: m
    | .cut u v => '1' :: u.write l (v.write r m)
  | .stop _, m => m

/-- The mask for the cells that are used by every `step`-th core with `k` discs, for all pairs `(k, step)`. Also returns how many cores had no certificate. -/
def findMask (K : Kind) (n depth low : Nat) (ks : List (Nat × Nat)) : String × List (Nat × Nat) := Id.run do
  let ps := plans K n depth ""
  let rs := Check.tables K n ps
  let mut us := rs.map fun _ => Used.no
  let mut bad := []
  for (k, step) in ks do
    let rk := rootsFor k rs
    let mut lost := 0
    let mut i := 0
    for L in leaves k do
      if i % step = 0 then
        match certify K n low rs rk L with
        | none => lost := lost + 1
        | some P => us := (us.zip P.starts).map fun (u, s) => u.add s.s
      i := i + 1
    bad := bad ++ [(k, lost)]
  return (String.ofList ((us.zip ps).foldr (fun (u, p) m => u.write p m) []), bad)

/-! ### Theorems -/

def eq (α a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) α a b
def refl (α a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) α a

def addTheorem (name : Name) (type value : Expr) : CoreM Unit := addDecl (.thmDecl { name, levelParams := [], type, value })
def addValue (name : Name) (type value : Expr) : CoreM Unit := addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-- `(tables K n ps).map (root k)` -/
def tablesExpr (K : Kind) (n k : Nat) (ps : Expr) : Expr :=
  mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Check.Root) (mkConst ``Root) (mkApp (mkConst ``root) (toExpr k)) (mkApp3 (mkConst ``Check.tables) (toExpr K) (toExpr n) ps)

/-- `table 3 (build K n p a₀ a₁ a₂)` -/
def tableExpr (K : Kind) (n : Nat) (p : Expr) (a₀ a₁ a₂ : Param) : Expr :=
  mkApp2 (mkConst ``table) (toExpr 3) (mkAppN (mkConst ``Check.build) #[toExpr K, toExpr n, p, toExpr a₀, toExpr a₁, toExpr a₂])

def Table.size : Table → Nat
  | .out => 1
  | .stop _ => 1
  | .split _ _ _ l r => 1 + l.size + r.size

/-- For a part of a table: `plan<i>`, `part<i>` and the theorem `built<i>`, that `part<i>` is `table 3 (build K n plan<i> a₀ a₁ a₂)`. Returns the number `i`. -/
partial def addPart (ns : Name) (K : Kind) (n : Nat) (next : IO.Ref Nat) (p : Plan) (a₀ a₁ a₂ : Param) (t : Table) : CoreM Nat := do
  let ty := mkConst ``Table
  let name := fun (s : String) (i : Nat) => ns.str s!"{s}{i}"
  match p, t with
  | .split ls _ pl pr, .split c e m l r =>
    if t.size > 40 then
      let (b, b') := match e with
        | 0 => ((a₀, m, a₂), (m, a₁, a₂))
        | 1 => ((a₁, m, a₀), (m, a₂, a₀))
        | 2 => ((a₂, m, a₁), (m, a₀, a₁))
        | _ => ((a₀, m, m), (m, a₁, a₁))
      let j ← addPart ns K n next pl b.1 b.2.1 b.2.2 l
      let j' ← addPart ns K n next pr b'.1 b'.2.1 b'.2.2 r
      let i ← next.modifyGet fun i => (i, i + 1)
      let c' := fun (x y : Expr) => mkAppN (mkConst ``Table.split) #[toExpr c, toExpr e, toExpr m, x, y]
      addValue (name "plan" i) (mkConst ``Plan) (mkApp4 (mkConst ``Plan.split) (toExpr ls) (toExpr e) (mkConst (name "plan" j)) (mkConst (name "plan" j')))
      let l := mkConst (name "part" j)
      let r := mkConst (name "part" j')
      addValue (name "part" i) ty (c' l r)
      let lhs := tableExpr K n (mkConst (name "plan" i)) a₀ a₁ a₂
      let x := tableExpr K n (mkConst (name "plan" j)) b.1 b.2.1 b.2.2
      let y := tableExpr K n (mkConst (name "plan" j')) b'.1 b'.2.1 b'.2.2
      addTheorem (name "built" i) (eq ty lhs (mkConst (name "part" i)))
        (mkAppN (mkConst ``split_table) #[lhs, x, y, l, r, toExpr c, toExpr e, toExpr m, refl ty (c' x y), mkConst (name "built" j), mkConst (name "built" j')])
      return i
    else small name ty
  | _, _ => small name ty
where
  small (name : String → Nat → Name) (ty : Expr) : CoreM Nat := do
    let i ← next.modifyGet fun i => (i, i + 1)
    addValue (name "plan" i) (mkConst ``Plan) (toExpr p)
    addValue (name "part" i) ty (toExpr t)
    addTheorem (name "built" i) (eq ty (tableExpr K n (mkConst (name "plan" i)) a₀ a₁ a₂) (mkConst (name "part" i))) (refl ty (toExpr t))
    return i

/-- For every `k`: `<K>.roots<k>`, the tables for cores with `k` discs, and `<K>.tables<k>`, that they are `(tables K n ps).map (root k)` with `ps = <K>.plans`. The bounds are computed only for `k = 3`. -/
def addTables (ns : Name) (K : Kind) (n depth : Nat) (mask : String) : CoreM Unit := do
  let ns := ns.str (letter K)
  let ps := plans K n depth mask
  let rs := Check.tables K n ps
  let ty := toTypeExpr (List Root)
  let rootTy := mkConst ``Root
  let next ← IO.mkRef 0
  -- the parts, for `k = 3`
  let mut es := #[]
  for (p, r) in ps.zip rs do
    let i ← addPart ns K n next p r.a₀ r.a₁ r.a₂ (table 3 r.table)
    es := es.push (r, i)
  let plan := toTypeExpr Plan
  addValue (ns.str "plans") (toTypeExpr (List Plan)) (es.foldr (fun (_, i) l => mkApp3 (mkConst ``List.cons [0]) plan (mkConst (ns.str s!"plan{i}")) l) (mkApp (mkConst ``List.nil [0]) plan))
  let pe := mkConst (ns.str "plans")
  let nil := mkApp (mkConst ``List.nil [0]) rootTy
  let cons := fun (r : Check.Root) (t l : Expr) => mkApp3 (mkConst ``List.cons [0]) rootTy (mkApp4 (mkConst ``Root.mk) (toExpr r.a₀) (toExpr r.a₁) (toExpr r.a₂) t) l
  let mut raw := nil
  let mut lit := nil
  let mut h := refl ty nil
  for (r, i) in es.reverse do
    let t := tableExpr K n (mkConst (ns.str s!"plan{i}")) r.a₀ r.a₁ r.a₂
    let t' := mkConst (ns.str s!"part{i}")
    h := mkAppN (mkConst ``cons_root) #[toExpr r.a₀, toExpr r.a₁, toExpr r.a₂, t, t', raw, lit, mkConst (ns.str s!"built{i}"), h]
    raw := cons r t raw
    lit := cons r t' lit
  let roots := fun (k : Nat) => mkConst (ns.str s!"roots{k}")
  addValue (ns.str "roots3") ty lit
  addTheorem (ns.str "tables3") (eq ty (tablesExpr K n 3 pe) (roots 3)) (mkApp6 (mkConst ``Eq.trans [1]) ty (tablesExpr K n 3 pe) raw (roots 3) (refl ty raw) h)
  -- the others
  for k in [4:n + 1] do
    addValue (ns.str s!"roots{k}") ty (toExpr (rs.map (root k)))
    addTheorem (ns.str s!"tables{k}") (eq ty (tablesExpr K n k pe) (roots k))
      (mkAppN (mkConst ``tables_later) #[mkApp3 (mkConst ``Check.tables) (toExpr K) (toExpr n) pe, roots 3, roots k, toExpr 3, toExpr (k - 3), mkConst (ns.str "tables3"), refl ty (roots k)])

/-- `states<k>`: the states after `d` steps. -/
def addStates (ns : Name) (k d : Nat) : CoreM Unit := do
  let ty := toTypeExpr (List State)
  let e := toExpr (cuts k d)
  addTheorem (ns.str s!"states{k}") (eq ty (mkApp2 (mkConst ``cuts) (toExpr k) (toExpr d)) e) (refl ty e)

/-- Cores with more cells than this are checked in parts, so that the kernel needs less memory. -/
def most : Nat := 250

/-- `Won … t d₀ d₁ d₂` for a part of a table with the certificate `s`: one theorem `<name>.part<i>` for every piece with at most `most` cells. `f` is `sh ok win` as arguments. Returns the proof. -/
partial def addWon (name : Name) (f : Array Expr) (next : IO.Ref Nat) (tab : Table) (s : Cert) (t d₀ d₁ d₂ : Expr) : CoreM Expr := do
  let bool := mkConst ``Bool
  let yes := refl bool (mkConst ``Bool.true)
  if s.count.1 > most then
    if let (.split _ e a l r, .cut D s s') := (tab, s) then
      let a := toExpr a
      let D := toExpr D
      let d := mkApp2 f[0]! a D
      let (u, v, c) := match e with
        | 0 => ((d₀, d, d₂), (d, d₁, d₂), ``Won.cut0)
        | 1 => ((d₁, d, d₀), (d, d₂, d₀), ``Won.cut1)
        | 2 => ((d₂, d, d₁), (d, d₀, d₁), ``Won.cut2)
        | _ => ((d₀, d, d), (d, d₁, d₁), ``Won.cut3)
      let h ← addWon name f next l s (mkApp (mkConst ``Table.left) t) u.1 u.2.1 u.2.2
      let h' ← addWon name f next r s' (mkApp (mkConst ``Table.right) t) v.1 v.2.1 v.2.2
      return mkAppN (mkConst c) (f ++ #[t, a, D, d₀, d₁, d₂, yes, yes, h, h'])
  let i ← next.modifyGet fun i => (i, i + 1)
  let part := name.str s!"part{i}"
  let cert := mkConst ``Cert
  let pred := .lam `s cert (eq bool (mkAppN (mkConst ``walk) (f ++ #[t, .bvar 0, d₀, d₁, d₂])) (mkConst ``Bool.true)) .default
  addTheorem part (mkAppN (mkConst ``Won) (f ++ #[t, d₀, d₁, d₂])) (mkApp4 (mkConst ``Exists.intro [1]) cert pred (toExpr s) yes)
  return mkConst part

/-- `Beaten K roots L` for a large core, in parts. -/
def addParts (name : Name) (K : Kind) (rk : List Root) (roots : Expr) (L : Leaf) (P : Proof) : CoreM Unit := do
  let yes := refl (mkConst ``Bool) (mkConst ``Bool.true)
  let (F, m, low, k) := (toExpr P.F, toExpr P.m, toExpr P.low, toExpr K)
  addValue (name.str "job") (mkConst ``Job) (mkApp3 (mkConst ``job) (toExpr L) F m)
  let J := mkConst (name.str "job")
  let f := #[mkApp2 (mkConst ``shape) k J, mkApp2 (mkConst ``ok) J low, mkApp3 (mkConst ``win) k J low]
  let next ← IO.mkRef 0
  let mut list := roots
  let mut hs := #[]
  for (r, b) in rk.zip P.starts do
    let (a₀, a₁, a₂) := (toExpr r.a₀, toExpr r.a₁, toExpr r.a₂)
    let (D₀, D₁, D₂) := (toExpr b.D₀, toExpr b.D₁, toExpr b.D₂)
    let h ← addWon name f next r.table b.s (mkApp (mkConst ``first) list) (mkApp2 f[0]! a₀ D₀) (mkApp2 f[0]! a₁ D₁) (mkApp2 f[0]! a₂ D₂)
    hs := hs.push (f ++ #[list, a₀, a₁, a₂, D₀, D₁, D₂, yes, yes, yes, yes, h])
    list := mkApp (mkConst ``others) list
  let h := hs.foldr (fun as h => mkAppN (mkConst ``WonRoots.cons) (as.push h)) (mkAppN (mkConst ``WonRoots.nil) f)
  addTheorem name (mkApp3 (mkConst ``Beaten) k roots (toExpr L)) (mkAppN (mkConst ``beaten_of_roots) #[k, roots, toExpr L, F, m, low, yes, h])

/-- `<K><k>.state<i>` for `a ≤ i < a + m`: all cores that begin with the state number `i` lose. `<K><k>.core<i>_<j>` is the theorem for one core. -/
def addCores (ns : Name) (K : Kind) (n depth low : Nat) (mask : String) (k d a m : Nat) : CoreM Unit := do
  let rs := Check.tables K n (plans K n depth mask)
  let rk := rootsFor k rs
  let roots := mkConst ((ns.str (letter K)).str s!"roots{k}")
  let ns := ns.str s!"{letter K}{k}"
  let leaf := mkConst ``Leaf
  let leaves := toTypeExpr (List Leaf)
  let mut i := a
  for s in ((cuts k d).drop a).take m do
    let Ls := finish k d s
    let mut names := #[]
    let mut es := #[]
    for (L, j) in Ls.zipIdx do
      let some P := certify K n low rs rk L | throwError "no certificate for core {j} of state {i}, {letter K} n = {n}, k = {k}"
      let name := ns.str s!"core{i}_{j}"
      if P.starts.foldl (fun c b => c + b.s.count.1) 0 > most then
        addParts name K rk roots L P
        names := names.push name
        es := es.push (toExpr L)
        continue
      let P := toExpr P
      let L := toExpr L
      -- `⟨P, rfl⟩`
      let pred := .lam `P (mkConst ``Proof) (eq (mkConst ``Bool) (mkApp4 (mkConst ``checkCore) (toExpr K) roots L (.bvar 0)) (mkConst ``Bool.true)) .default
      addTheorem name (mkApp3 (mkConst ``Beaten) (toExpr K) roots L) (mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Proof) pred P (refl (mkConst ``Bool) (mkConst ``Bool.true)))
      names := names.push name
      es := es.push L
    -- all cores of the state
    let mut l := mkApp (mkConst ``List.nil [0]) leaf
    let mut h := mkApp2 (mkConst ``AllBeaten.nil) (toExpr K) roots
    for j in [0:names.size] do
      let j := names.size - 1 - j
      h := mkApp6 (mkConst ``AllBeaten.cons) (toExpr K) roots es[j]! l (mkConst names[j]!) h
      l := mkApp3 (mkConst ``List.cons [0]) leaf es[j]! l
    let fin := mkApp3 (mkConst ``finish) (toExpr k) (toExpr d) (toExpr s)
    -- `finish k d s = l`
    let motive := .lam `l leaves (mkApp3 (mkConst ``AllBeaten) (toExpr K) roots (.bvar 0)) .default
    let he := mkApp2 (mkConst ``id [0]) (eq leaves l fin) (refl leaves l)
    addTheorem (ns.str s!"state{i}") (mkApp3 (mkConst ``AllBeaten) (toExpr K) roots fin) (mkApp6 (mkConst ``Eq.subst [1]) leaves motive l fin he h)
    i := i + 1

/-- `<K><k>.all`: all states lose. -/
def joinStates (ns : Name) (K : Kind) (k d : Nat) : CoreM Unit := do
  let roots := mkConst ((ns.str (letter K)).str s!"roots{k}")
  let nk := ns.str s!"{letter K}{k}"
  let ss := (cuts k d).toArray
  let state := mkConst ``State
  let mut l := mkApp (mkConst ``List.nil [0]) state
  let mut h := mkApp4 (mkConst ``StatesBeaten.nil) (toExpr K) roots (toExpr k) (toExpr d)
  for i in [0:ss.size] do
    let i := ss.size - 1 - i
    let s := toExpr ss[i]!
    h := mkAppN (mkConst ``StatesBeaten.cons) #[toExpr K, roots, toExpr k, toExpr d, s, l, mkConst (nk.str s!"state{i}"), h]
    l := mkApp3 (mkConst ``List.cons [0]) state s l
  addTheorem (nk.str "all") (mkAppN (mkConst ``StatesBeaten) #[toExpr K, roots, toExpr k, toExpr d, l]) h

end

end Packed

end Cores

end Malfatti
