import Modules.Rigidity.Reduce
import Mathlib.Logic.Relation

/-!
# The leaves of the `n = 4` case tree

`Malfatti.Four.melissen_four_of_leaves` (in `Modules.CaseTree.Main`) proves `MelissenConjecture 4` from the
twenty statements below. Each is a small geometric statement about a rigid optimal packing of four discs
(`Packing.RigidOptimal`) with prescribed contacts, of one of two kinds:

* **kill**: the contacts cannot occur (conclusion `False`, or a statement that rules a pattern out);
* **compare**: the contacts force `area ≤ greedyArea T 4`.

The case tree that uses them is complete by construction: every contact pattern allowed by the rigidity
counts of `Modules.Rigidity.Count` satisfies the hypotheses of at least one leaf (a kernel-checked enumeration,
`Modules.CaseTree.Classify`). The hypothesis `P.RigidOptimal` is included everywhere so that a leaf may use any
of its consequences; most leaves only need positive radii.

Conventions. Corner `X` is where sides `X + 1` and `X + 2` meet; side `X` is opposite it. A disc is
*at corner `X`* (`AtCorner`) if it touches both sides through `X`. `Touches D E` is tangency of the
boundary circles (external for packings).

| leaf | kind | content | label |
|---|---|---|---|
| `Interstice` | kill | four pairwise touching discs: one touches no side | INTERSTICE |
| `ConeSeparation` | kill | with the incircle, discs in different corner cones do not touch | 4c |
| `CellClosed` | kill | discs reached from the inner of two corner discs at `X` miss side `X` | CELL |
| `RowOfThree` | kill | three pairwise touching discs on one side enclose the middle one | K4 − e |
| `MalfattiSeparates` | kill | a disc on side `X` cannot touch the Malfatti disc at `X` | K4 − e |
| `GapUnique` | kill | the gap disc on a side next to the first chain disc is unique | K4 − e |
| `CornerCycle` | kill | four discs at one corner do not touch in a 4-cycle | CELL |
| `ChainIncircle` | compare | incircle + three discs touching two sides each | 4.003, 4.009, 4.011 |
| `Stacked4001` … `Stacked4008` | compare | incircle + first chain disc + gap disc + one more | 4.001, 4.002, 4.004 – 4.008, 4.010 |
| `CornerMalfatti4012` | compare | incircle + Malfatti triple in a corner region | 4.012 |
| `MalfattiChain4040`, `MalfattiGap4041`, `MalfattiInterstice4043` | compare | Malfatti circles + one disc | 4.040, 4.041, 4.043 |
| `Apex4042` | compare | three corner discs, two kept apart by a disc on their side | 4.042 |

The compare leaves are the configuration theorems of `Modules.Comparison.Config` restated for packings;
they are closed in `Modules.Leaves`. The last column is the label used in the docstrings: a contact type
`4.xxx` (see `Modules`) or the name of the kill lemma (`4c` is lemma 4(c) of `Modules.Kill.Incircle`,
`K4 − e` the separation lemmas of `Modules.Kill.Separation`).
-/

namespace Malfatti

namespace Four

open Variational Triangle

variable {T : Triangle}

/-- Disc `D` is at corner `X`: it touches the two sides `X + 1` and `X + 2` through `X`. -/
def AtCorner (T : Triangle) (D : Disc) (X : Fin 3) : Prop :=
  TouchesSide T D (X + 1) ∧ TouchesSide T D (X + 2)

/-- The point `c` lies in the closed cone of corner `X` at the incentre, spanned by the normals of the
two sides through `X`. -/
def InCone (T : Triangle) (X : Fin 3) (c : ℝ × ℝ) : Prop :=
  0 ≤ cross (T.normal (X + 1)) c ∧ 0 ≤ cross c (T.normal (X + 2))

/-- Four pairwise distinct labels. -/
def Distinct4 (a b c d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- One step of a chain of touching discs that never visits disc `o`. -/
def TouchAvoid (P : Packing T 4) (o u v : Fin 4) : Prop :=
  u ≠ o ∧ v ≠ o ∧ u ≠ v ∧ Touches (P.disc u) (P.disc v)

namespace Leaf

/-! ### Kill leaves -/

/-- **INTERSTICE.** Of four pairwise touching discs, one lies in the curvilinear triangle bounded by the
other three, so it touches no side. (True for any four pairwise touching discs with positive radii in the
triangle.) -/
def Interstice : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    (∀ i j, i ≠ j → Touches (P.disc i) (P.disc j)) → ∃ i, ∀ k, ¬ TouchesSide T (P.disc i) k

/-- **Cone separation (lemma 4(c), `Modules.Kill.Incircle`).** If the packing contains the incircle,
two other discs whose centres lie in the cones of different corners do not touch: the incircle and its
three touching points cut the triangle into the three corner regions. (True for any two discs with positive radii in the triangle,
outside the incircle.) -/
def ConeSeparation : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (i₀ j l : Fin 4) (X Y : Fin 3), P.disc i₀ = incircle → j ≠ i₀ → l ≠ i₀ → j ≠ l → X ≠ Y →
      InCone T X (P.disc j).centre → InCone T Y (P.disc l).centre → ¬ Touches (P.disc j) (P.disc l)

/-- **CELL (closure).** Two different discs `a`, `b` at corner `X` that do not touch side `X` lie on the
bisector of `X`; the inner one (nearer the vertex) lies in the cell of the outer one, the region cut off by
the outer disc and the two sides. A disc touching a disc of the cell, other than the outer disc, lies in the
cell, and the cell does not reach side `X`. So every disc reached from the inner disc by a chain of
touching discs avoiding the outer disc misses side `X`. (Needs only positive radii.) -/
def CellClosed : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (X : Fin 3) (a b : Fin 4), a ≠ b →
      AtCorner T (P.disc a) X → ¬ TouchesSide T (P.disc a) X →
      AtCorner T (P.disc b) X → ¬ TouchesSide T (P.disc b) X →
      ∃ i o, ((i = a ∧ o = b) ∨ (i = b ∧ o = a)) ∧
        ∀ w, Relation.TransGen (TouchAvoid P o) i w → ¬ TouchesSide T (P.disc w) X

/-- **Row of three (separation).** Three pairwise touching discs `p, q, w` standing on the same side `k`
form a row; the middle one `m` lies in the curvilinear triangle bounded by the outer two and side `k`. So
`m` touches no other side, and a fourth disc `v` touching `m` lies in that curvilinear triangle too and
touches no side other than `k`. (Needs only positive radii.) -/
def RowOfThree : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (p q w v : Fin 4) (k : Fin 3), Distinct4 p q w v →
      Touches (P.disc p) (P.disc q) → Touches (P.disc p) (P.disc w) → Touches (P.disc q) (P.disc w) →
      TouchesSide T (P.disc p) k → TouchesSide T (P.disc q) k → TouchesSide T (P.disc w) k →
      ∃ m, (m = p ∨ m = q ∨ m = w) ∧ (∀ k', k' ≠ k → ¬ TouchesSide T (P.disc m) k') ∧
        (Touches (P.disc v) (P.disc m) → ∀ k', k' ≠ k → ¬ TouchesSide T (P.disc v) k')

/-- **The Malfatti circles separate.** If discs `M 0, M 1, M 2` stand at the three corners and touch
pairwise (they are the Malfatti circles), they cut the triangle into three corner cells, three side gaps
and a central interstice. The regions next to side `X` (the side gap on `X` and the cells at the two ends
of `X`) are not next to `M X`, so a fourth disc touching side `X` does not touch `M X`. -/
def MalfattiSeparates : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (M : Fin 3 → Fin 4) (w : Fin 4) (X : Fin 3), Function.Injective M → (∀ Y, w ≠ M Y) →
      (∀ Y, AtCorner T (P.disc (M Y)) Y) → (∀ Y, Touches (P.disc (M Y)) (P.disc (M (Y + 1)))) →
      TouchesSide T (P.disc w) X → ¬ Touches (P.disc w) (P.disc (M X))

/-- **The gap disc is unique.** With the incircle `I` and the first chain disc `P₁` at corner `X`
(touching the two sides and `I`), a disc on a side `k` through `X` touching `I` and `P₁` is the gap disc,
whose radius and position are determined (`Triangle.gap_disc`). Two different discs cannot both be it. -/
def GapUnique : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (iI iP u w : Fin 4) (X k : Fin 3), u ≠ w → (k = X + 1 ∨ k = X + 2) →
      (∀ k, TouchesSide T (P.disc iI) k) → AtCorner T (P.disc iP) X → Touches (P.disc iP) (P.disc iI) →
      TouchesSide T (P.disc u) k → Touches (P.disc u) (P.disc iI) → Touches (P.disc u) (P.disc iP) →
      TouchesSide T (P.disc w) k → Touches (P.disc w) (P.disc iI) → Touches (P.disc w) (P.disc iP) → False

/-- **No 4-cycle at a corner.** Discs at the same corner `X` are corner discs on the bisector, and two of
them that touch have radius ratio `t_X²`. Around a 4-cycle the ratios multiply to `1`, so two opposite discs
have the same radius, hence coincide. -/
def CornerCycle : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (X : Fin 3) (a b c d : Fin 4), a ≠ c → b ≠ d →
      AtCorner T (P.disc a) X → AtCorner T (P.disc b) X → AtCorner T (P.disc c) X →
      AtCorner T (P.disc d) X →
      Touches (P.disc a) (P.disc b) → Touches (P.disc b) (P.disc c) → Touches (P.disc c) (P.disc d) →
      Touches (P.disc d) (P.disc a) → False

/-! ### Compare leaves -/

/-- **Incircle and three corner discs** (greedy types 4.003, 4.009, 4.011 and their relatives): in each
corner the radii form a chain with ratio at most `t²`, so the area is at most a chain area. -/
def ChainIncircle : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ i₀ : Fin 4, (∀ k, TouchesSide T (P.disc i₀) k) → (∀ j, j ≠ i₀ → (P.sidesOf j).card = 2) →
      P.area ≤ greedyArea T 4

/-- **Type 4.001**: incircle `I`, first chain disc `P` at `X`, gap disc `Q` on side `k`, and a disc `D`
on side `k` touching `P` and `Q`. -/
def Stacked4001 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (iI iP iQ iD : Fin 4) (X k : Fin 3), Distinct4 iI iP iQ iD → (k = X + 1 ∨ k = X + 2) →
      (∀ k, TouchesSide T (P.disc iI) k) → AtCorner T (P.disc iP) X → Touches (P.disc iP) (P.disc iI) →
      TouchesSide T (P.disc iQ) k → Touches (P.disc iQ) (P.disc iI) → Touches (P.disc iQ) (P.disc iP) →
      TouchesSide T (P.disc iD) k → Touches (P.disc iD) (P.disc iP) → Touches (P.disc iD) (P.disc iQ) →
      P.area ≤ greedyArea T 4

/-- **Type 4.005**: as 4.001, but `D` touches `I` and `Q`. -/
def Stacked4005 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (iI iP iQ iD : Fin 4) (X k : Fin 3), Distinct4 iI iP iQ iD → (k = X + 1 ∨ k = X + 2) →
      (∀ k, TouchesSide T (P.disc iI) k) → AtCorner T (P.disc iP) X → Touches (P.disc iP) (P.disc iI) →
      TouchesSide T (P.disc iQ) k → Touches (P.disc iQ) (P.disc iI) → Touches (P.disc iQ) (P.disc iP) →
      TouchesSide T (P.disc iD) k → Touches (P.disc iD) (P.disc iI) → Touches (P.disc iD) (P.disc iQ) →
      P.area ≤ greedyArea T 4

/-- **Type 4.006**: incircle, first chain disc `P`, gap disc `Q`, and a disc `D` touching `I`, `P`, `Q`. -/
def Stacked4006 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (iI iP iQ iD : Fin 4) (X k : Fin 3), Distinct4 iI iP iQ iD → (k = X + 1 ∨ k = X + 2) →
      (∀ k, TouchesSide T (P.disc iI) k) → AtCorner T (P.disc iP) X → Touches (P.disc iP) (P.disc iI) →
      TouchesSide T (P.disc iQ) k → Touches (P.disc iQ) (P.disc iI) → Touches (P.disc iQ) (P.disc iP) →
      Touches (P.disc iD) (P.disc iI) → Touches (P.disc iD) (P.disc iP) → Touches (P.disc iD) (P.disc iQ) →
      P.area ≤ greedyArea T 4

/-- **Type 4.007**: incircle, first chain disc `P` at `X`, and the gap discs on both sides of `P`. -/
def Stacked4007 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (iI iP iQ iQ' : Fin 4) (X : Fin 3), Distinct4 iI iP iQ iQ' →
      (∀ k, TouchesSide T (P.disc iI) k) → AtCorner T (P.disc iP) X → Touches (P.disc iP) (P.disc iI) →
      TouchesSide T (P.disc iQ) (X + 1) → Touches (P.disc iQ) (P.disc iI) →
      Touches (P.disc iQ) (P.disc iP) →
      TouchesSide T (P.disc iQ') (X + 2) → Touches (P.disc iQ') (P.disc iI) →
      Touches (P.disc iQ') (P.disc iP) →
      P.area ≤ greedyArea T 4

/-- **Type 4.004**: incircle, the first two chain discs `P`, `P₂` at `X`, and the gap disc `Q`. -/
def Stacked4004 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (iI iP iP₂ iQ : Fin 4) (X k : Fin 3), Distinct4 iI iP iP₂ iQ → (k = X + 1 ∨ k = X + 2) →
      (∀ k, TouchesSide T (P.disc iI) k) → AtCorner T (P.disc iP) X → Touches (P.disc iP) (P.disc iI) →
      AtCorner T (P.disc iP₂) X → Touches (P.disc iP₂) (P.disc iP) →
      TouchesSide T (P.disc iQ) k → Touches (P.disc iQ) (P.disc iI) → Touches (P.disc iQ) (P.disc iP) →
      P.area ≤ greedyArea T 4

/-- **Type 4.002**: incircle, the first two chain discs `P`, `P₂` at `X`, and a disc `D` on side `k`
touching `P` and `P₂`. -/
def Stacked4002 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (iI iP iP₂ iD : Fin 4) (X k : Fin 3), Distinct4 iI iP iP₂ iD → (k = X + 1 ∨ k = X + 2) →
      (∀ k, TouchesSide T (P.disc iI) k) → AtCorner T (P.disc iP) X → Touches (P.disc iP) (P.disc iI) →
      AtCorner T (P.disc iP₂) X → Touches (P.disc iP₂) (P.disc iP) →
      TouchesSide T (P.disc iD) k → Touches (P.disc iD) (P.disc iP) → Touches (P.disc iD) (P.disc iP₂) →
      P.area ≤ greedyArea T 4

/-- **Types 4.008 and 4.010**: incircle, first chain disc `P` at `X`, gap disc `Q` on a side `k` through
`X`, and the first chain disc `C` at another corner `Y`. -/
def Stacked4008 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (iI iP iQ iC : Fin 4) (X k Y : Fin 3), Distinct4 iI iP iQ iC → (k = X + 1 ∨ k = X + 2) → X ≠ Y →
      (∀ k, TouchesSide T (P.disc iI) k) → AtCorner T (P.disc iP) X → Touches (P.disc iP) (P.disc iI) →
      TouchesSide T (P.disc iQ) k → Touches (P.disc iQ) (P.disc iI) → Touches (P.disc iQ) (P.disc iP) →
      AtCorner T (P.disc iC) Y → Touches (P.disc iC) (P.disc iI) →
      P.area ≤ greedyArea T 4

/-- **Type 4.012**: incircle `I`, a disc `C` at corner `X`, and discs `E₁`, `E₂` on the two sides through
`X`, each touching `I` and `C`, touching each other. -/
def CornerMalfatti4012 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (iI iC iE₁ iE₂ : Fin 4) (X : Fin 3), Distinct4 iI iC iE₁ iE₂ →
      (∀ k, TouchesSide T (P.disc iI) k) → AtCorner T (P.disc iC) X →
      TouchesSide T (P.disc iE₁) (X + 1) → Touches (P.disc iE₁) (P.disc iI) →
      Touches (P.disc iE₁) (P.disc iC) →
      TouchesSide T (P.disc iE₂) (X + 2) → Touches (P.disc iE₂) (P.disc iI) →
      Touches (P.disc iE₂) (P.disc iC) →
      Touches (P.disc iE₁) (P.disc iE₂) → P.area ≤ greedyArea T 4

/-- **Type 4.040**: the Malfatti circles `M 0, M 1, M 2` (at the three corners, pairwise touching) and a
disc `D` at corner `X` touching `M X`. -/
def MalfattiChain4040 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (M : Fin 3 → Fin 4) (d : Fin 4) (X : Fin 3), Function.Injective M → (∀ Y, d ≠ M Y) →
      (∀ Y, AtCorner T (P.disc (M Y)) Y) → (∀ Y, Touches (P.disc (M Y)) (P.disc (M (Y + 1)))) →
      AtCorner T (P.disc d) X → Touches (P.disc d) (P.disc (M X)) → P.area ≤ greedyArea T 4

/-- **Type 4.041**: the Malfatti circles and a disc `D` on side `X + 1` touching `M X` and `M (X + 2)`
(the two Malfatti circles standing on that side). -/
def MalfattiGap4041 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (M : Fin 3 → Fin 4) (d : Fin 4) (X : Fin 3), Function.Injective M → (∀ Y, d ≠ M Y) →
      (∀ Y, AtCorner T (P.disc (M Y)) Y) → (∀ Y, Touches (P.disc (M Y)) (P.disc (M (Y + 1)))) →
      TouchesSide T (P.disc d) (X + 1) → Touches (P.disc d) (P.disc (M X)) →
      Touches (P.disc d) (P.disc (M (X + 2))) → P.area ≤ greedyArea T 4

/-- **Type 4.043**: the Malfatti circles and a disc touching all three. -/
def MalfattiInterstice4043 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (M : Fin 3 → Fin 4) (d : Fin 4), Function.Injective M → (∀ Y, d ≠ M Y) →
      (∀ Y, AtCorner T (P.disc (M Y)) Y) → (∀ Y, Touches (P.disc (M Y)) (P.disc (M (Y + 1)))) →
      (∀ Y, Touches (P.disc d) (P.disc (M Y))) → P.area ≤ greedyArea T 4

/-- **Type 4.042**: discs `A`, `B`, `C` at the corners `X`, `X + 1`, `X + 2`; `C` touches `A` and `B`; a disc
`D` on side `X + 2` touches `A`, `B` and `C`. -/
def Apex4042 : Prop :=
  ∀ (T : Triangle) (P : Packing T 4), P.RigidOptimal →
    ∀ (iA iB iC iD : Fin 4) (X : Fin 3), Distinct4 iA iB iC iD →
      AtCorner T (P.disc iA) X → AtCorner T (P.disc iB) (X + 1) → AtCorner T (P.disc iC) (X + 2) →
      TouchesSide T (P.disc iD) (X + 2) →
      Touches (P.disc iC) (P.disc iA) → Touches (P.disc iC) (P.disc iB) →
      Touches (P.disc iD) (P.disc iA) → Touches (P.disc iD) (P.disc iB) → Touches (P.disc iD) (P.disc iC) →
      P.area ≤ greedyArea T 4

end Leaf

end Four

end Malfatti
