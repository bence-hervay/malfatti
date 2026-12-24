import Definitions
import Modules
import Results

/-!
# Audit of the compiled libraries

Run from `lean/` after `lake build`: `lake env lean scripts/Audit.lean` (or `python3 scripts/check.py`).
The file fails (an error, so a nonzero exit) unless all of the following hold.

1. **No escape hatches.** No constant of `Definitions`, `Modules` or `Results` is an axiom, an opaque
   constant or a quotient, is unsafe or partial, or has an `extern` or `implemented_by` attribute. The one
   tolerated exception is a compiler auxiliary `f._unsafe_rec`, which Lean generates for the compiled code of a
   definition `f` by well-founded recursion: it is not used by any proof (the kernel rejects safe constants
   that refer to partial ones), and it is listed in the output. The same holds for the checks of the cores
   (`Checker.Leaf`, `Checker.Check`, `Checker.Enumerate`, `Packed.Check`), except that a definition in `Packed.Check` may
   have another implementation in compiled code: this check is only evaluated by the kernel.
2. **Root modules are only imports.** `Definitions.lean`, `Modules.lean` and `Results.lean` declare nothing.
3. **`Definitions` depends only on Mathlib.** Every constant of `Definitions` refers only to constants of
   Mathlib, its dependencies, Lean's core or `Definitions` itself.
4. **The results.** Each theorem below exists, depends only on the axioms `propext`, `Classical.choice` and
   `Quot.sound`, and its statement unfolds (through `Definitions`) to Mathlib and core notions only: no
   constant of `Modules` or `Results` is reachable from it.
-/

open Lean Elab Command

namespace Audit

/-- The main theorems. -/
def results : List Name :=
  [`Malfatti.melissen_one, `Malfatti.melissen_two, `Malfatti.melissen_three, `Malfatti.melissen_four,
   `Malfatti.Statement.euclideanMelissen_one, `Malfatti.Statement.euclideanMelissen_two,
   `Malfatti.Statement.euclideanMelissen_three, `Malfatti.Statement.euclideanMelissen_four,
   `Malfatti.Statement.isGreatest_four, `Malfatti.Statement.volume_iUnion_le_four,
   `Malfatti.Statement.greedyIsOptimal, `Malfatti.Statement.greedy_area, `Malfatti.Statement.exists_isGreedy_triangle]

/-- The libraries of this project. -/
def ours : List Name := [`Definitions, `Modules, `Results]

/-- The checks of the cores: programs that the proofs talk about. (`Checker.Propose` only makes proposals.) -/
def checks : List Name := [`Checker.Leaf, `Checker.Check, `Checker.Enumerate, `Packed.Check]

/-- Roots of the modules that `Definitions` and the statements may use: Mathlib, its dependencies, core. -/
def trusted : List Name :=
  [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets, `ImportGraph,
   `LeanSearchClient]

/-- The standard axioms. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `_unknown

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Constants that `ci` refers to in its type and value (and, for an inductive type, its constructors). -/
def uses (ci : ConstantInfo) : Array Name :=
  let vs := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]
  match ci with
  | .inductInfo d => vs ++ d.ctors.toArray
  | _ => vs

elab "#audit" : command => do
  let env ← getEnv
  let mut problems : Array String := #[]
  let mut counts : Std.HashMap Name Nat := {}
  let mut auxiliaries : Array Name := #[]
  let mut defs : Array ConstantInfo := #[]
  -- 1, 2: every constant of our libraries
  for (name, ci) in env.constants.map₁.toList do
    let m := moduleOf env name
    let lib := m.getRoot
    unless ours.contains lib || checks.contains m do continue
    counts := counts.insert lib (counts.getD lib 0 + 1)
    if ours.contains m then problems := problems.push s!"{name} is declared in the root module {m}"
    if lib == `Definitions then defs := defs.push ci
    match ci with
    | .axiomInfo _ => problems := problems.push s!"axiom {name}"
    | .opaqueInfo _ => problems := problems.push s!"opaque {name}"
    | .quotInfo _ => problems := problems.push s!"quot {name}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then
      if name.components.getLast? == some `_unsafe_rec && !ci.isUnsafe then
        auxiliaries := auxiliaries.push name
      else
        problems := problems.push s!"{if ci.isUnsafe then "unsafe" else "partial"} {name}"
    if (Compiler.getImplementedBy? env name).isSome && m != `Packed.Check then problems := problems.push s!"implemented_by {name}"
    if isExtern env name then problems := problems.push s!"extern {name}"
  -- 3: Definitions refers only to trusted constants and to itself
  for ci in defs do
    for c in uses ci do
      let r := (moduleOf env c).getRoot
      unless trusted.contains r || r == `Definitions do
        problems := problems.push s!"Definitions constant {ci.name} uses {c} from {moduleOf env c}"
  -- 4: the results
  let mut lines : Array String := #[]
  for n in results do
    let some ci := env.find? n
      | problems := problems.push s!"missing theorem {n}"; continue
    let axs ← liftCoreM <| collectAxioms n
    for a in axs do
      unless standardAxioms.contains a do problems := problems.push s!"{n} depends on the axiom {a}"
    let mut todo := ci.type.getUsedConstants.toList
    let mut seen : NameSet := {}
    let mut viaDefinitions : NameSet := {}
    while !todo.isEmpty do
      let c := todo.head!
      todo := todo.tail!
      if seen.contains c then continue
      seen := seen.insert c
      let r := (moduleOf env c).getRoot
      if trusted.contains r then continue
      if r == `Definitions then
        viaDefinitions := viaDefinitions.insert c
        if let some cci := env.find? c then todo := todo ++ (uses cci).toList
      else
        problems := problems.push s!"the statement of {n} refers to {c} from {moduleOf env c}"
    lines := lines.push s!"{n}: {kindOf ci} in {moduleOf env n}; axioms {axs.toList}; \
      {viaDefinitions.size} constants of Definitions in its statement"
  let countList := (ours ++ [`Checker, `Packed]).map fun l => s!"{l} {counts.getD l 0}"
  logInfo m!"constants: {", ".intercalate countList}\n\
    compiler auxiliaries (partial, unused by proofs): {auxiliaries.toList}\n\
    {"\n".intercalate lines.toList}"
  if problems.isEmpty then
    logInfo "audit passed"
  else
    logError m!"audit FAILED:\n{"\n".intercalate problems.toList}"

end Audit

#audit
