import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

/-!
# Type 4.042: the box checker (computable part)

A rational branch-and-bound checker for the core inequality of type 4.042 (see `Modules.Comparison.Config.ApexBox` for the
real-number statement and the soundness proof, and `generators/apex/gen4042.py` for the
generator of the certificates).

Boxes live in the coordinates `(x, y, γ, W)`: the shape coordinates `x = t_X`, `y = t_Y` of the two base
corners, the square root `γ` of the apex disc's radius, and `W = (1 - γ²) · 2z/(1 - z²)`. A certificate is
a list of natural numbers read in preorder: a number `d < 4` bisects coordinate `d`; a number `≥ 4` is a
leaf, which packs a tag (which check closes the box), a greedy candidate and four dyadic witnesses
(enclosures of `α`, `β` with denominator `2²⁰`).

Everything here is plain `ℚ` arithmetic, evaluated by the kernel (`decide +kernel`).
-/

namespace Malfatti.Apex

/-- `T(t) = 2t/(1 - t²)` (`= cot (X/2)` for `t = t_X`). -/
def Tq (t : ℚ) : ℚ := 2 * t / (1 - t * t)

/-- `cos 4φ` for `t = tan φ`. -/
def cos4q (t : ℚ) : ℚ := ((1 - t * t) * (1 - t * t) - 4 * (t * t)) / ((1 + t * t) * (1 + t * t))

/-- A lower bound for `sin 4φ` on `[t₀, t₁]`. -/
def sin4lo (t0 t1 : ℚ) : ℚ := 4 * t0 * (1 - t1 * t1) / ((1 + t1 * t1) * (1 + t1 * t1))

/-- An upper bound for `sin 4φ` on `[t₀, t₁]`. -/
def sin4hi (t0 t1 : ℚ) : ℚ := min 1 (4 * t1 * (1 - t0 * t0) / ((1 + t0 * t0) * (1 + t0 * t0)))

/-- Chain sums `t⁴ + t⁸ + …` (`n` terms, `n ≤ 3`). -/
def csq (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => (t * t) * (t * t)
  | 2 => (t * t) * (t * t) + ((t * t) * (t * t)) * ((t * t) * (t * t))
  | _ => (t * t) * (t * t) + ((t * t) * (t * t)) * ((t * t) * (t * t))
      + ((t * t) * (t * t)) * ((t * t) * (t * t)) * ((t * t) * (t * t))

/-- The ten allocations of three corner discs. -/
def candOf : ℕ → ℕ × ℕ × ℕ
  | 1 => (2, 1, 0) | 2 => (2, 0, 1) | 3 => (1, 2, 0) | 4 => (0, 2, 1) | 5 => (1, 0, 2)
  | 6 => (0, 1, 2) | 7 => (3, 0, 0) | 8 => (0, 3, 0) | 9 => (0, 0, 3) | _ => (1, 1, 1)

/-- Interval product, lower end. -/
def mlo (a0 a1 b0 b1 : ℚ) : ℚ := min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1))

/-- Interval product, upper end. -/
def mhi (a0 a1 b0 b1 : ℚ) : ℚ := max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1))

/-- `min |u|` over `u ∈ [l, h]`. -/
def absLo (l h : ℚ) : ℚ := max (max l (-h)) 0

/-- `max |u|` over `u ∈ [l, h]`. -/
def absHi (l h : ℚ) : ℚ := max h (-l)

/-- A box in the coordinates `(x, y, γ, W)`. -/
structure Box where
  x0 : ℚ
  x1 : ℚ
  y0 : ℚ
  y1 : ℚ
  g0 : ℚ
  g1 : ℚ
  W0 : ℚ
  W1 : ℚ
  deriving DecidableEq

namespace Box

variable (b : Box)

/-- Basic sanity of a box (it lies in `[0,1]³ × [0, ∞)` and is non-empty). -/
def sane : Bool :=
  decide (0 ≤ b.x0) && decide (b.x0 ≤ b.x1) && decide (b.x1 ≤ 1) && decide (0 ≤ b.y0) &&
  decide (b.y0 ≤ b.y1) && decide (b.y1 ≤ 1) && decide (0 ≤ b.g0) && decide (b.g0 ≤ b.g1) &&
  decide (b.g1 ≤ 1) && decide (0 ≤ b.W0) && decide (b.W0 ≤ b.W1)

/-- Lower bound for `z = (1 - xy)/(x + y)`. -/
def zlo : ℚ := (1 - b.x1 * b.y1) / (b.x1 + b.y1)

/-- Whether the upper bound for `z` is below `1`. -/
def zhiOK : Bool := decide (0 < b.x0 + b.y0) && decide (1 - b.x0 * b.y0 < b.x0 + b.y0)

/-- Upper bound for `z`. -/
def zhi : ℚ := (1 - b.x0 * b.y0) / (b.x0 + b.y0)

/-- Lower bound for `W`. -/
def Wlo : ℚ := max b.W0 (Tq b.zlo * (1 - b.g1 * b.g1))

/-- Upper bound for `W`. -/
def Whi : ℚ :=
  if b.zhiOK then min (min b.W1 (2 * b.g1)) (Tq b.zhi * (1 - b.g0 * b.g0)) else min b.W1 (2 * b.g1)

/-- Common preconditions of the leaf checks. -/
def pre : Bool := b.sane && decide (0 < b.x1 + b.y1) && decide (b.zlo < 1)

/-- Lower bound for the greedy candidate `k` at the box's lower corner. -/
def Glo (k : ℕ) : ℚ :=
  1 + csq b.x0 (candOf k).1 + csq b.y0 (candOf k).2.1 + csq b.zlo (candOf k).2.2

/-- Bisect coordinate `d`, keeping the lower (`up = false`) or upper half. -/
def half (d : ℕ) (up : Bool) : Box :=
  match d with
  | 0 => if up then { b with x0 := (b.x0 + b.x1) / 2 } else { b with x1 := (b.x0 + b.x1) / 2 }
  | 1 => if up then { b with y0 := (b.y0 + b.y1) / 2 } else { b with y1 := (b.y0 + b.y1) / 2 }
  | 2 => if up then { b with g0 := (b.g0 + b.g1) / 2 } else { b with g1 := (b.g0 + b.g1) / 2 }
  | _ => if up then { b with W0 := (b.W0 + b.W1) / 2 } else { b with W1 := (b.W0 + b.W1) / 2 }

end Box

/-- `w` is a certified lower bound for the root `α` of `(1 - α²) T + W = 2αγ`. -/
def loOK (t0 Wl g1 w : ℚ) : Bool :=
  decide (w = 0) || (decide (0 ≤ w) && decide (w ≤ 1) && decide (0 ≤ Tq t0 * (1 - w * w) + Wl - 2 * w * g1))

/-- `w` is a certified upper bound for the root `α` of `(1 - α²) T + W = 2αγ`. -/
def hiOK (t1 Wh g0 w : ℚ) : Bool :=
  decide (w = 1) ||
    (decide (t1 < 1) && decide (0 ≤ w) && decide (w ≤ 1) && decide (Tq t1 * (1 - w * w) + Wh - 2 * w * g0 ≤ 0))

/-- Leaf witnesses: enclosures `[aLo, aHi]` of `α` and `[bLo, bHi]` of `β`. -/
structure Wit where
  aLo : ℚ
  aHi : ℚ
  bLo : ℚ
  bHi : ℚ

namespace Wit

variable (w : Wit) (b : Box)

/-- The witnesses are certified. -/
def ok : Bool :=
  loOK b.x0 b.Wlo b.g1 w.aLo && hiOK b.x1 b.Whi b.g0 w.aHi &&
  loOK b.y0 b.Wlo b.g1 w.bLo && hiOK b.y1 b.Whi b.g0 w.bHi

/-- Upper bound for `ρ = γ - W/(α + β)`. -/
def rhi : ℚ := if 0 < w.aHi + w.bHi then min 1 (b.g1 - b.Wlo / (w.aHi + w.bHi)) else 1

/-- Lower bound for `ρ`. -/
def rlo : ℚ := if 0 < w.aLo + w.bLo then max 0 (b.g0 - b.Whi / (w.aLo + w.bLo)) else 0

/-- Upper bound for the area `α⁴ + β⁴ + γ⁴ + ρ⁴`. -/
def areaHi : ℚ :=
  (w.aHi * w.aHi) * (w.aHi * w.aHi) + (w.bHi * w.bHi) * (w.bHi * w.bHi) +
    (b.g1 * b.g1) * (b.g1 * b.g1) + (w.rhi b * w.rhi b) * (w.rhi b * w.rhi b)

/-- Enclosure of `s = (α - β)(γ - ρ)`. -/
def sLo : ℚ := mlo (w.aLo - w.bHi) (w.aHi - w.bLo) (b.g0 - w.rhi b) (b.g1 - w.rlo b)
def sHi : ℚ := mhi (w.aLo - w.bHi) (w.aHi - w.bLo) (b.g0 - w.rhi b) (b.g1 - w.rlo b)

/-- Enclosure of `1 - ρ²`. -/
def orLo : ℚ := 1 - w.rhi b * w.rhi b
def orHi : ℚ := 1 - w.rlo b * w.rlo b

/-- Enclosure of `u = 1 - γ² - (1 - ρ²) cos4 x - s sin4 x`. -/
def uLo : ℚ := (1 - b.g1 * b.g1) - mhi (w.orLo b) (w.orHi b) (cos4q b.x1) (cos4q b.x0)
    - mhi (w.sLo b) (w.sHi b) (sin4lo b.x0 b.x1) (sin4hi b.x0 b.x1)
def uHi : ℚ := (1 - b.g0 * b.g0) - mlo (w.orLo b) (w.orHi b) (cos4q b.x1) (cos4q b.x0)
    - mlo (w.sLo b) (w.sHi b) (sin4lo b.x0 b.x1) (sin4hi b.x0 b.x1)

/-- Enclosure of `v = -W - (1 - ρ²) sin4 x + s cos4 x`. -/
def vLo : ℚ := -b.Whi - mhi (w.orLo b) (w.orHi b) (sin4lo b.x0 b.x1) (sin4hi b.x0 b.x1)
    + mlo (w.sLo b) (w.sHi b) (cos4q b.x1) (cos4q b.x0)
def vHi : ℚ := -b.Wlo - mlo (w.orLo b) (w.orHi b) (sin4lo b.x0 b.x1) (sin4hi b.x0 b.x1)
    + mhi (w.sLo b) (w.sHi b) (cos4q b.x1) (cos4q b.x0)

end Wit

/-- The leaf check with tag `tag`, greedy candidate `k` and witnesses `w`. Tags: `0` the shape is not a
triangle; `1` no admissible `W`; `2` no admissible `ρ`; `3` area below the greedy candidate; `4` the base discs
would overlap; `5` the apex disc misses the side disc; `6` the apex disc overlaps the side disc. -/
def checkLeaf (b : Box) (tag k : ℕ) (w : Wit) : Bool :=
  match tag with
  | 0 => decide ((1 + b.x1) * (1 + b.y1) ≤ 2)
  | 1 => b.pre && decide (b.Whi < b.Wlo)
  | 2 => b.pre && w.ok b && decide (w.rhi b < 0)
  | 3 => b.pre && w.ok b && decide (w.areaHi b < b.Glo k)
  | 4 => b.pre && w.ok b && decide (w.rhi b * (w.aHi + w.bHi) < w.aLo * w.bLo)
  | 5 => b.pre && w.ok b && decide ((b.g1 * b.g1 + w.rhi b * w.rhi b) * (b.g1 * b.g1 + w.rhi b * w.rhi b) <
      absLo (w.uLo b) (w.uHi b) * absLo (w.uLo b) (w.uHi b) + absLo (w.vLo b) (w.vHi b) * absLo (w.vLo b) (w.vHi b))
  | _ => b.pre && w.ok b && decide (absHi (w.uLo b) (w.uHi b) * absHi (w.uLo b) (w.uHi b) +
      absHi (w.vLo b) (w.vHi b) * absHi (w.vLo b) (w.vHi b) <
      (b.g0 * b.g0 + w.rlo b * w.rlo b) * (b.g0 * b.g0 + w.rlo b * w.rlo b))

/-- Denominator of the witnesses. -/
def wden : ℚ := 1048576

/-- Decode a leaf number `n ≥ 4`: `n - 4 = tag + 8 (k + 16 (a + 2²¹ (a' + 2²¹ (b + 2²¹ b'))))`. -/
def decodeLeaf (n : ℕ) : ℕ × ℕ × Wit :=
  let m := n - 4
  let tag := m % 8
  let m := m / 8
  let k := m % 16
  let m := m / 16
  let a := m % 2097152
  let m := m / 2097152
  let a' := m % 2097152
  let m := m / 2097152
  let c := m % 2097152
  let c' := m / 2097152
  (tag, k, ⟨(a : ℚ) / wden, (a' : ℚ) / wden, (c : ℚ) / wden, (c' : ℚ) / wden⟩)

/-- Run a certificate on a box (fuel `n` bounds the depth). Returns the unread rest of the list. A box
for which `ext` answers `true` is accepted (used to glue certificates proved in separate files). -/
def run (ext : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | n + 1, b, t :: ts =>
    if t < 4 then
      match run ext n (b.half t false) ts with
      | some ts' => run ext n (b.half t true) ts'
      | none => none
    else if t = 4 + 7 then
      if ext b then some ts else none
    else
      let d := decodeLeaf t
      if checkLeaf b d.1 d.2.1 d.2.2 then some ts else none

/-- A certificate closes the box `b`. -/
def closes (ext : Box → Bool) (b : Box) (l : List ℕ) : Bool :=
  match run ext 60 b l with
  | some [] => true
  | _ => false

end Malfatti.Apex
