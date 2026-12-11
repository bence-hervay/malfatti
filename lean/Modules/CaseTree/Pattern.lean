import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# Contact patterns of four discs (the combinatorial layer of the `n = 4` case tree)

A **pattern** records which of four discs touches which of the three sides and which pairs of discs
touch. Side masks are numbers `< 8` (bit `k` of `sᵢ`: disc `i` touches side `k`); the six disc pairs are
booleans. Everything here is computable and cheap, so that the kernel can enumerate patterns
(`Modules.CaseTree.Classify`).

* `Pat.adm`: the rigidity counts of `Modules.Rigidity.Count` for four discs: at most one disc touches three
  sides, and for every nonempty set `K` of discs, `3 |K| ≤ #(side contacts of K) + #(disc contacts
  meeting K)`.
* `chk…`: one boolean test per leaf of the case tree (`Modules.CaseTree.Leaves`), taking the labels of the
  discs and corners involved. `checkCert p c` runs the test named by the tag of a certificate `c`.

Conventions as in `Modules.CaseTree.Leaves`: corner `X` is where sides `X + 1`, `X + 2` meet.
-/

namespace Malfatti

namespace Four

/-- A contact pattern of four discs. -/
structure Pat where
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e12 : Bool
  e13 : Bool
  e23 : Bool
  deriving DecidableEq

namespace Pat

variable (p : Pat)

/-- The side mask of disc `i`. -/
def mask : Fin 4 → ℕ
  | 0 => p.s0
  | 1 => p.s1
  | 2 => p.s2
  | 3 => p.s3

/-- Disc `i` touches side `k`. -/
def sd (i : Fin 4) (k : Fin 3) : Bool := (p.mask i).testBit k.val

/-- Discs `i` and `j` touch (`false` on the diagonal). -/
def ad : Fin 4 → Fin 4 → Bool
  | 0, 1 => p.e01 | 1, 0 => p.e01
  | 0, 2 => p.e02 | 2, 0 => p.e02
  | 0, 3 => p.e03 | 3, 0 => p.e03
  | 1, 2 => p.e12 | 2, 1 => p.e12
  | 1, 3 => p.e13 | 3, 1 => p.e13
  | 2, 3 => p.e23 | 3, 2 => p.e23
  | _, _ => false

/-- Number of sides touched by disc `i`. -/
def nsides (i : Fin 4) : ℕ := (p.sd i 0).toNat + (p.sd i 1).toNat + (p.sd i 2).toNat

/-- `i ∈ K` for the set `K` coded by the bits of `m`. -/
def inK (m : ℕ) (i : Fin 4) : Bool := m.testBit i.val

/-- `|K|`. -/
def cK (m : ℕ) : ℕ := (inK m 0).toNat + (inK m 1).toNat + (inK m 2).toNat + (inK m 3).toNat

/-- Number of side contacts of discs in `K`. -/
def sK (m : ℕ) : ℕ :=
  cond (inK m 0) (p.nsides 0) 0 + cond (inK m 1) (p.nsides 1) 0 + cond (inK m 2) (p.nsides 2) 0
    + cond (inK m 3) (p.nsides 3) 0

/-- Number of disc contacts meeting `K`. -/
def dK (m : ℕ) : ℕ :=
  ((inK m 0 || inK m 1) && p.e01).toNat + ((inK m 0 || inK m 2) && p.e02).toNat
    + ((inK m 0 || inK m 3) && p.e03).toNat + ((inK m 1 || inK m 2) && p.e12).toNat
    + ((inK m 1 || inK m 3) && p.e13).toNat + ((inK m 2 || inK m 3) && p.e23).toNat

/-- The local count for the set coded by `m`. -/
def locOK (m : ℕ) : Bool := Nat.ble (3 * cK m) (p.sK m + p.dK m)

/-- At most one disc touches all three sides. -/
def oneInc : Bool :=
  Nat.ble ((p.nsides 0 == 3).toNat + (p.nsides 1 == 3).toNat + (p.nsides 2 == 3).toNat
    + (p.nsides 3 == 3).toNat) 1

/-- **The rigidity counts.** (The single discs and the whole set come first, so that most patterns are
rejected early.) -/
def adm : Bool :=
  p.locOK 1 && p.locOK 2 && p.locOK 4 && p.locOK 8 && p.locOK 15 && p.oneInc &&
  p.locOK 3 && p.locOK 5 && p.locOK 6 && p.locOK 7 && p.locOK 9 && p.locOK 10 && p.locOK 11 &&
  p.locOK 12 && p.locOK 13 && p.locOK 14

/-- Disc `i` touches the two sides through corner `X`. -/
def atC (i : Fin 4) (X : Fin 3) : Bool := p.sd i (X + 1) && p.sd i (X + 2)

/-- Disc `i` touches exactly the two sides through corner `X`. -/
def corner (i : Fin 4) (X : Fin 3) : Bool := p.atC i X && !p.sd i X

/-- Disc `i` touches all three sides. -/
def inc (i : Fin 4) : Bool := p.sd i 0 && p.sd i 1 && p.sd i 2

/-- Disc `i` touches a side other than `k`. -/
def other (i : Fin 4) (k : Fin 3) : Bool := p.sd i (k + 1) || p.sd i (k + 2)

end Pat

/-- The disc `m Y` of a triple of labels. -/
def sel3 (m0 m1 m2 : Fin 4) : Fin 3 → Fin 4
  | 0 => m0
  | 1 => m1
  | 2 => m2

/-- The corner `c j` of a quadruple. -/
def sel4 (c0 c1 c2 c3 : Fin 3) : Fin 4 → Fin 3
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3

/-- Four pairwise distinct labels. -/
def dist4 (a b c d : Fin 4) : Bool :=
  !(a.val == b.val) && !(a.val == c.val) && !(a.val == d.val) && !(b.val == c.val) &&
  !(b.val == d.val) && !(c.val == d.val)

/-- `k` is one of the two sides through corner `X`. -/
def sideAt (X k : Fin 3) : Bool := k.val == (X + 1).val || k.val == (X + 2).val

/-! ### The tests, one per leaf -/

section Checks

variable (p : Pat)

/-- `Interstice`: all six pairs touch and every disc touches a side. -/
def chkINT : Bool :=
  p.ad 0 1 && p.ad 0 2 && p.ad 0 3 && p.ad 1 2 && p.ad 1 3 && p.ad 2 3 &&
  (p.sd 0 0 || p.sd 0 1 || p.sd 0 2) && (p.sd 1 0 || p.sd 1 1 || p.sd 1 2) &&
  (p.sd 2 0 || p.sd 2 1 || p.sd 2 2) && (p.sd 3 0 || p.sd 3 1 || p.sd 3 2)

/-- A cone assignment `c` of the discs other than `I`: each touches no side opposite its corner, and
touching discs have the same corner. -/
def validCones (I : Fin 4) (c0 c1 c2 c3 : Fin 3) : Bool :=
  ((List.finRange 4).all fun j => j.val == I.val || !p.sd j (sel4 c0 c1 c2 c3 j)) &&
  ((List.finRange 4).all fun j => (List.finRange 4).all fun l =>
    j.val == I.val || l.val == I.val || !p.ad j l || (sel4 c0 c1 c2 c3 j).val == (sel4 c0 c1 c2 c3 l).val)

/-- `ConeSeparation`: disc `I` touches the three sides and no cone assignment of the others exists. -/
def chkCONE (I : Fin 4) : Bool :=
  p.inc I && !((List.finRange 3).any fun c0 => (List.finRange 3).any fun c1 =>
    (List.finRange 3).any fun c2 => (List.finRange 3).any fun c3 => validCones p I c0 c1 c2 c3)

/-- A chain of touching discs from `s`, through the other two discs `u`, `v` only, ends at a disc on
side `X`. -/
def reach (s u v : Fin 4) (X : Fin 3) : Bool :=
  (p.ad s u && (p.sd u X || (p.ad u v && p.sd v X))) || (p.ad s v && (p.sd v X || (p.ad v u && p.sd u X)))

/-- `CellClosed`: discs `a ≠ b` at corner `X` (not touching side `X`), and from each a chain avoiding
the other reaches side `X`. -/
def chkPATH (a b u v : Fin 4) (X : Fin 3) : Bool :=
  dist4 a b u v && p.corner a X && p.corner b X && reach p a u v X && reach p b u v X

/-- `RowOfThree`: `p, q, w` pairwise touching on side `k`, and each of them touches another side or is
touched by `v`, which touches another side. -/
def chkROW3 (a b c v : Fin 4) (k : Fin 3) : Bool :=
  dist4 a b c v && p.ad a b && p.ad a c && p.ad b c && p.sd a k && p.sd b k && p.sd c k &&
  (p.other a k || (p.ad v a && p.other v k)) && (p.other b k || (p.ad v b && p.other v k)) &&
  (p.other c k || (p.ad v c && p.other v k))

/-- A Malfatti triple: `m Y` at corner `Y`, pairwise touching. -/
def malf (m0 m1 m2 : Fin 4) : Bool :=
  p.atC m0 0 && p.atC m1 1 && p.atC m2 2 && p.ad m0 m1 && p.ad m1 m2 && p.ad m2 m0

/-- `MalfattiSeparates`: a Malfatti triple and a disc `w` on side `X` touching the Malfatti disc at `X`. -/
def chkMALF (m0 m1 m2 w : Fin 4) (X : Fin 3) : Bool :=
  dist4 m0 m1 m2 w && malf p m0 m1 m2 && p.sd w X && p.ad w (sel3 m0 m1 m2 X)

/-- The incircle `I` and the first chain disc `P` at `X`. -/
def chainOne (I P : Fin 4) (X : Fin 3) : Bool := p.inc I && p.atC P X && p.ad P I

/-- `Q` on side `k`, touching `I` and `P` (the gap disc). -/
def gapAt (I P Q : Fin 4) (k : Fin 3) : Bool := p.sd Q k && p.ad Q I && p.ad Q P

/-- `GapUnique`. -/
def chkGAPU (I P u w : Fin 4) (X k : Fin 3) : Bool :=
  dist4 I P u w && sideAt X k && chainOne p I P X && gapAt p I P u k && gapAt p I P w k

/-- `CornerCycle`. -/
def chkCYC (a b c d : Fin 4) (X : Fin 3) : Bool :=
  dist4 a b c d && p.atC a X && p.atC b X && p.atC c X && p.atC d X &&
  p.ad a b && p.ad b c && p.ad c d && p.ad d a

/-- `ChainIncircle`: `I` touches three sides, the others exactly two. -/
def chkCHAIN (I a b c : Fin 4) : Bool :=
  dist4 I a b c && p.inc I && p.nsides a == 2 && p.nsides b == 2 && p.nsides c == 2

/-- `Stacked4001`. -/
def chk4001 (I P Q D : Fin 4) (X k : Fin 3) : Bool :=
  dist4 I P Q D && sideAt X k && chainOne p I P X && gapAt p I P Q k &&
  p.sd D k && p.ad D P && p.ad D Q

/-- `Stacked4005`. -/
def chk4005 (I P Q D : Fin 4) (X k : Fin 3) : Bool :=
  dist4 I P Q D && sideAt X k && chainOne p I P X && gapAt p I P Q k &&
  p.sd D k && p.ad D I && p.ad D Q

/-- `Stacked4006`. -/
def chk4006 (I P Q D : Fin 4) (X k : Fin 3) : Bool :=
  dist4 I P Q D && sideAt X k && chainOne p I P X && gapAt p I P Q k &&
  p.ad D I && p.ad D P && p.ad D Q

/-- `Stacked4007`. -/
def chk4007 (I P Q Q' : Fin 4) (X : Fin 3) : Bool :=
  dist4 I P Q Q' && chainOne p I P X && gapAt p I P Q (X + 1) && gapAt p I P Q' (X + 2)

/-- `Stacked4004`. -/
def chk4004 (I P P₂ Q : Fin 4) (X k : Fin 3) : Bool :=
  dist4 I P P₂ Q && sideAt X k && chainOne p I P X && p.atC P₂ X && p.ad P₂ P && gapAt p I P Q k

/-- `Stacked4002`. -/
def chk4002 (I P P₂ D : Fin 4) (X k : Fin 3) : Bool :=
  dist4 I P P₂ D && sideAt X k && chainOne p I P X && p.atC P₂ X && p.ad P₂ P &&
  p.sd D k && p.ad D P && p.ad D P₂

/-- `Stacked4008`. -/
def chk4008 (I P Q C : Fin 4) (X k Y : Fin 3) : Bool :=
  dist4 I P Q C && sideAt X k && !(X.val == Y.val) && chainOne p I P X && gapAt p I P Q k &&
  p.atC C Y && p.ad C I

/-- `CornerMalfatti4012`. -/
def chk4012 (I C E₁ E₂ : Fin 4) (X : Fin 3) : Bool :=
  dist4 I C E₁ E₂ && p.inc I && p.atC C X && p.sd E₁ (X + 1) && p.ad E₁ I && p.ad E₁ C &&
  p.sd E₂ (X + 2) && p.ad E₂ I && p.ad E₂ C && p.ad E₁ E₂

/-- `MalfattiChain4040`. -/
def chk4040 (m0 m1 m2 d : Fin 4) (X : Fin 3) : Bool :=
  dist4 m0 m1 m2 d && malf p m0 m1 m2 && p.atC d X && p.ad d (sel3 m0 m1 m2 X)

/-- `MalfattiGap4041`. -/
def chk4041 (m0 m1 m2 d : Fin 4) (X : Fin 3) : Bool :=
  dist4 m0 m1 m2 d && malf p m0 m1 m2 && p.sd d (X + 1) && p.ad d (sel3 m0 m1 m2 X) &&
  p.ad d (sel3 m0 m1 m2 (X + 2))

/-- `MalfattiInterstice4043`. -/
def chk4043 (m0 m1 m2 d : Fin 4) : Bool :=
  dist4 m0 m1 m2 d && malf p m0 m1 m2 && p.ad d m0 && p.ad d m1 && p.ad d m2

/-- `Apex4042`. -/
def chk4042 (A B C D : Fin 4) (X : Fin 3) : Bool :=
  dist4 A B C D && p.atC A X && p.atC B (X + 1) && p.atC C (X + 2) && p.sd D (X + 2) &&
  p.ad C A && p.ad C B && p.ad D A && p.ad D B && p.ad D C

end Checks

/-- A certificate: which leaf applies (`tag`) and to which discs and corners. -/
structure Cert where
  tag : ℕ
  a : Fin 4
  b : Fin 4
  c : Fin 4
  d : Fin 4
  X : Fin 3
  k : Fin 3
  Y : Fin 3

/-- Run the test named by the certificate. -/
def checkCert (p : Pat) (c : Cert) : Bool :=
  match c.tag with
  | 0 => chkINT p
  | 1 => chkCONE p c.a
  | 2 => chkPATH p c.a c.b c.c c.d c.X
  | 3 => chkROW3 p c.a c.b c.c c.d c.k
  | 4 => chkMALF p c.a c.b c.c c.d c.X
  | 5 => chkGAPU p c.a c.b c.c c.d c.X c.k
  | 6 => chkCYC p c.a c.b c.c c.d c.X
  | 7 => chkCHAIN p c.a c.b c.c c.d
  | 8 => chk4001 p c.a c.b c.c c.d c.X c.k
  | 9 => chk4005 p c.a c.b c.c c.d c.X c.k
  | 10 => chk4006 p c.a c.b c.c c.d c.X c.k
  | 11 => chk4007 p c.a c.b c.c c.d c.X
  | 12 => chk4004 p c.a c.b c.c c.d c.X c.k
  | 13 => chk4002 p c.a c.b c.c c.d c.X c.k
  | 14 => chk4008 p c.a c.b c.c c.d c.X c.k c.Y
  | 15 => chk4012 p c.a c.b c.c c.d c.X
  | 16 => chk4040 p c.a c.b c.c c.d c.X
  | 17 => chk4041 p c.a c.b c.c c.d c.X
  | 18 => chk4043 p c.a c.b c.c c.d
  | 19 => chk4042 p c.a c.b c.c c.d c.X
  | _ => false

/-- The key of a pattern (for the certificate table). -/
def Pat.key (p : Pat) : ℕ :=
  p.s0 + 8 * p.s1 + 64 * p.s2 + 512 * p.s3 +
  4096 * (p.e01.toNat + 2 * p.e02.toNat + 4 * p.e03.toNat + 8 * p.e12.toNat + 16 * p.e13.toNat +
    32 * p.e23.toNat)

end Four

end Malfatti
