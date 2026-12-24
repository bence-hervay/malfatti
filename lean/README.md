# The Lean proof

This directory is a Lean 4 project (Lean `v4.34.1`, Mathlib `v4.34.1`) that solves the Malfatti problem
for up to sixteen discs: in every triangle, no `n ≤ 16` non-overlapping discs have a larger total area than
the first `n` discs that are placed greedily. There is no `sorry`. For up to ten discs every proof is checked by Lean's
kernel, without `native_decide` and without new axioms: each of these theorems depends only on
`propext`, `Classical.choice` and `Quot.sound`. For eleven to sixteen discs (`Sixteen.lean`) compiled code runs the checks,
with `native_decide`, which adds 968 axioms.

There are three proofs. They share the first step: an optimal packing exists and is rigid.

* **Cores** ([`Modules/Cores/`](Modules/Cores/README.md)): `Statement.greedyIsOptimal_ten` in `Ten.lean` with the kernel alone, and
  `Statement.greedyIsOptimal_sixteen` in `Sixteen.lean` with `native_decide`. The theory is part of the default build, the
  two theorems are not: `lake build Ten` takes about two CPU hours and `lake build Sixteen` about 350. The compiled files can be
  fetched instead, see [below](#ten-and-sixteen-discs).
* **One certificate for each contact graph** ([`Modules/General/`](Modules/General/README.md)) proves
  `Statement.greedyIsOptimal` for `n ≤ 5`. Six discs (`Statement.greedyIsOptimal_six` in `Six.lean`) are not part of the
  default build either: `lake build Six`.
* **Case by case** for `n ≤ 4`, with polynomial inequalities. These theorems bound the area by the best corner-chain
  packing, which is the greedy packing for `n ≤ 4` (`Statement.greedy_area`):

| n | normal form | Euclidean form | proof |
|---|---|---|---|
| 1 | `melissen_one` | `Statement.euclideanMelissen_one` | the incircle is the largest disc |
| 2 | `melissen_two` | `Statement.euclideanMelissen_two` | a separating line, then convexity |
| 3 | `melissen_three` | `Statement.euclideanMelissen_three` | reduction to rigid packings, four contact patterns, Goldberg's theorem |
| 4 | `melissen_four` | `Statement.euclideanMelissen_four` | reduction to rigid packings, a case tree enumerated by the kernel, 20 leaves |

For four discs the optimum is determined exactly: `Statement.isGreatest_four` says that the greedy value
is the largest total area, and that some four discs attain it. `Statement.volume_iUnion_le_four` states the
same bound for Mathlib's Lebesgue measure of the region the four discs cover. All names are in the namespace
`Malfatti`.

## What you need to trust

The statements use Mathlib and the six short files of `Definitions/` (338 lines with the root file, most
of them comments). `Definitions/` imports only Mathlib; `Results/` states the main theorems and takes the
last steps of their proofs.

**The Euclidean form** (`Definitions/Euclidean.lean`) uses only Mathlib notions: a triangle is three
affinely independent points of `EuclideanSpace ℝ (Fin 2)`, a disc is a closed ball inside their convex
hull, discs may touch but their interiors are disjoint, the angles are Mathlib's `∠` and `ρ` is Mathlib's
inradius.

```lean
noncomputable def tanQuarter (X : ℝ) : ℝ := Real.tan ((π - X) / 4)

noncomputable def chainValue (t : Fin 3 → ℝ) (m : Fin 3 → ℕ) : ℝ :=
  1 + ∑ X, ∑ j ∈ Finset.Icc 1 (m X), t X ^ (4 * j)

noncomputable def greedyValue (t : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ⨆ m : {m : Fin 3 → ℕ // ∑ X, m X + 1 = n}, chainValue t m

def EuclideanMelissen (n : ℕ) : Prop :=
  ∀ (A B C : Plane) (hABC : AffineIndependent ℝ ![A, B, C]) (c : Fin n → Plane) (r : Fin n → ℝ),
    (∀ i, 0 ≤ r i) →
    (∀ i, Metric.closedBall (c i) (r i) ⊆ convexHull ℝ {A, B, C}) →
    (Pairwise fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) →
    ∑ i, π * r i ^ 2 ≤
      π * (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Plane).inradius ^ 2 *
        greedyValue ![tanQuarter (∠ B A C), tanQuarter (∠ A B C), tanQuarter (∠ A C B)] n
```

`chainValue t m` is the area, in units of `π ρ²`, of the incircle together with the first `m X` discs of
the chain of discs inscribed in each corner `X` (their radii are `ρ t_X ^ (2j)`), and `greedyValue t n` is
the largest such area with `n - 1` chain discs in all.

**The normal form** (`Definitions/Triangle.lean`, `Disc.lean`, `Greedy.lean`, `Melissen.lean`) is what the
proofs work with: the triangle is scaled to inradius `1` with the incircle at the origin and is described by
the numbers `t_X ∈ (0, 1)` with `t₀ t₁ + t₁ t₂ + t₂ t₀ = 1`; a disc lies inside when its centre `c` and radius
`r` satisfy `⟪u_k, c⟫ + r ≤ 1` for the three side normals `u_k`. `MelissenConjecture n` says that every packing
of `n` discs has `∑ r_i² ≤ greedyArea T n`. `Modules/Euclidean/` proves `EuclideanMelissen n ↔
MelissenConjecture n` for every `n`, so the reader may check either form.

**Greedy placement** (`Definitions/EuclideanGreedy.lean`) is defined for closed balls in any set: `IsGreedy S c r`
says that every disc lies in `S`, does not overlap the earlier ones, and that no such disc is larger. When there
are several largest discs, each choice is covered. `GreedyIsOptimal n` compares the first `n` greedy discs with any `n`
discs in the triangle, and `Statement.exists_isGreedy_triangle` says that discs can always be placed greedily. For
`n ≤ 4`, `Statement.greedy_area` says that the area is `π ρ² · greedyValue t n`. From five discs on the greedy packing
also uses discs outside the corner chains, and `greedyValue` would be the wrong bound.

## Building

```
cd lean
lake exe cache get     # Mathlib's compiled files
lake build             # one to five discs
lake build Six         # six discs, optional
lake build Ten         # ten discs, optional
```

Building `Results.lean` prints the axioms of the main theorems, and `Six.lean`, `Ten.lean` and `Sixteen.lean` those of the theorem in them.

Measured on a virtual machine with 2 vCPUs (Intel Xeon Platinum 8581C) and 7.7 GiB of memory that other jobs
were using at the same time. The certificates of the general method take about 3 minutes for five discs and
about 30 more for six, with at most 1.6 GiB per process. Everything else (measured on 11 December 2026,
before the general method was added) took 31 minutes from a clean start (`.lake/build` removed, Mathlib's
files present). It ran in three steps, `lake build Modules.CaseTree.CertTable`, then `lake build
Modules.CaseTree.Classify` (so that the largest process ran alone), then `lake build`. Lake ran the 133 Lean
processes two at a time; one after the other they would take 58 minutes. Peak resident memory per process,
with the private part in parentheses (the rest is mapped `.olean` files, shared between processes):

| module | wall time | peak memory (private) |
|---|---|---|
| `Modules/CaseTree/Classify.lean` (the kernel enumeration) | 60 s | 2.9 GiB (2.5 GiB) |
| `Modules/Comparison/IntersticeCerts/interstice_part3.lean` | 185 s | 2.8 GiB (1.9 GiB) |
| `Modules/Comparison/IntersticeCerts/interstice_part8.lean` | 164 s | 2.1 GiB (2.0 GiB) |
| `Modules/Comparison/IntersticeCerts/interstice.lean` | 138 s | 2.7 GiB (1.2 GiB) |
| `Modules/Comparison/ChainCerts/a_210_part2.lean` | 118 s | 2.1 GiB (1.3 GiB) |
| `Modules/Comparison/IntersticeCerts/interstice_part7.lean` | 84 s | 2.7 GiB (2.0 GiB) |
| any other module | at most 117 s | at most 2.9 GiB (1.6 GiB) |

Apart from `Classify.lean`, which ran alone, two processes running at the same time used at most about
3.3 GiB of private memory together (the sum of their peaks). The private figures are the stable ones. The
resident figures also count mapped `.olean` pages, which the operating system keeps or drops depending on
how much memory is free, so on a quieter machine they can be higher (see `Classify` under Checking).

## Checking

```
python3 scripts/check.py                   # build, screen the sources, audit the compiled constants
python3 scripts/check.py --leanchecker     # also replay every module in leanchecker
python3 scripts/check.py --six             # the same for six discs, too
python3 scripts/check.py --ten             # the same for ten discs, too
```

On the machine above `python3 scripts/check.py --six --leanchecker --jobs 2` passed on 23 December 2026.
Replaying the 337 modules that there were then in `leanchecker`, two at a time, took 41 minutes. The modules for the cores came later and
were replayed on 24 December 2026. The largest module is
`Modules.CaseTree.Classify`: 78 s, with a peak of 2.6 GiB resident memory, 2.45 GiB of it private. Later,
with the same machine otherwise idle, the same `leanchecker` call took 61 s and 64 s in two runs and peaked
at 3.4 and 3.5 GiB resident, 2.45 and 2.44 GiB of it private, so allow about 3.5 GiB of memory for it.

`scripts/check.py` screens the sources for `sorry`, `native_decide`, axioms, unsafe or partial code,
metaprograms and unusual options, and checks the imports. `scripts/Audit.lean` then inspects every
compiled constant of the three libraries: no axioms, no opaque, unsafe, `extern` or `implemented_by`
constants (the only partial ones are called `_unsafe_rec`: Lean generates them for the compiled code of
recursive functions, and no proof uses them), `Definitions` refers only to Mathlib and to itself,
the root files declare nothing, and each main theorem depends only on the three standard axioms and states
only Mathlib and `Definitions` notions. The programs that check the cores (`Checker/`, `Packed/`) are screened and
audited as well. In `Checker/`, which `native_decide` compiles, no definition is replaced by other compiled code.

## Ten and sixteen discs

```
python3 scripts/fetch.py 10                  # up to ten discs, kernel only
python3 scripts/fetch.py 10 --replay all     # and every proof through the kernel again, about two CPU hours
python3 scripts/fetch.py 16                  # up to sixteen discs, native_decide
python3 scripts/fetch.py 16 --rerun 3        # and three random units again from their sources
```

`scripts/fetch.py` downloads the compiled units (`N10/`, `N16/Units/`) from the
[release](https://github.com/bence-hervay/malfatti/releases/tag/discs-16), compares their SHA-256, and compares the checker they
were built with to the one here. Then it compiles the last files, which put the units together, and looks at the axioms: only
the standard ones for ten discs, and in addition one for each use of `native_decide` for sixteen. The files stay in
`.lake/proofs/`. `leanchecker` can replay the units for ten discs, so they do not have to be trusted. For sixteen discs this would only
show that the axioms fit together, so there `--rerun` does the computation again.

## Layout

| path | contents |
|---|---|
| `Definitions/` | the statements' definitions (see above) |
| `Modules/Basic/` | facts about the definitions: the side normals, discs, the incircle, corner chains, the greedy value |
| `Modules/Euclidean/` | the equivalence of the Euclidean and the normal form, that the greedy bound is attained, and the bound for Lebesgue measure |
| `Modules/Two/` | two discs: the separating line |
| `Modules/Rigidity/` | optimal packings exist and are locked; the reduction to rigid optimal packings and their contact counts |
| `Modules/Three/` | three discs: the four contact patterns |
| `Modules/Comparison/` | arrangements compared with the greedy value: Goldberg's theorem, the gap disc, the four-disc types, and their polynomial certificates |
| `Modules/CaseTree/` | four discs: contact patterns, the certificate table and its kernel check (`Four.classify`), and the reduction to the leaves |
| `Modules/Kill/` | contact patterns of four discs that cannot occur |
| `Modules/Leaves/` | the leaves of the case tree |
| `Modules/General/` | the general method, with its own [README](Modules/General/README.md) |
| `Modules/Cores/` | the method with cores, with its own [README](Modules/Cores/README.md) and the [proof written out](Modules/Cores/PROOF.md) |
| `Checker/`, `Packed/` | the two programs that check the cores, for compiled code and for the kernel |
| `Results/` | the main theorems: one file per `n ≤ 4`, and `Greedy.lean` for `n ≤ 5` |
| `Six.lean`, `Ten.lean`, `Sixteen.lean` | six, ten and sixteen discs, not in the default build |
| `N10/`, `N16/` | the generated units for ten and sixteen discs |
| `scripts/` | `check.py`, `Audit.lean` and `fetch.py` |
| `generators/` | the Python programs that wrote the certificate files |

## Certificates and their generators

Some files in `Modules/` are generated: exact polynomial certificates (positivity of a polynomial on a
region, as a nonnegative combination of products of the region's constraints, checked by `ring` or
`linear_combination` and `positivity`), a branch-and-bound tree over boxes checked by `decide +kernel`, and
the table of the case tree. The kernel checks all of them, so their generators are not part of what needs
to be trusted; they are here so that the files can be reproduced.

| generator | writes | method |
|---|---|---|
| `generators/handelman/gen_lean_4040.py` | `Modules/Comparison/MalfattiChainCerts.lean`, `ChainCerts/` | Handelman certificates, contact type 4.040 |
| `generators/handelman/gen_lean_4041.py` | `Modules/Comparison/MalfattiGapCerts.lean`, `GapCerts/` | Handelman certificate, contact type 4.041 |
| `generators/handelman/gen_lean_4043.py` | `Modules/Comparison/MalfattiIntersticeCerts.lean`, `IntersticeCerts/` | Handelman certificate, contact type 4.043 |
| `generators/apex/gen4042_lean.py` | `Modules/Comparison/Config/ApexCert/` | exact branch and bound in four variables, contact type 4.042 |
| `generators/cert4012.py` | `Modules/Comparison/Config/Cert4012.lean` | Bernstein form of degree 32, contact type 4.012 |
| `generators/casetree.py` | `Modules/CaseTree/CertTable.lean` | a leaf for every admissible contact pattern of four discs |
| `generators/general/gen_tables.py` | `Modules/General/TableData.lean` | tables of arctan(exp x) and exp x, checked entry by entry in Lean |
| `generators/general/gen_certs.py` | `Modules/General/Certs/` | the cell certificates of the general method, found in floating point and checked with natural numbers |
| `generators/cores/kernel.py 10` | `N10/` | which cells are cut, and a list of units; the certificates are found while Lean builds a unit |
| `generators/cores/native.py 16` | `N16/` | a list of units of about 20 minutes each |
| `generators/goldberg.py --lean` | the certificate in `Modules/Comparison/Goldberg.lean` | Handelman certificate for Goldberg's inequality |

```
cd lean
uv run --with sympy python generators/check.py
```

regenerates all of them except the units for ten and sixteen discs into a temporary directory and compares them with the files here; every one is
reproduced byte for byte (a few minutes). The Handelman emitters start from the exact certificates in
`generators/handelman/data/`. The linear programs that found those certificates are
`generators/handelman/type40*_certs.py` (with `handelman.py`; they need `highspy` and `python-flint` as
well). The stored certificates came from earlier settings of the search: rerun now, the search for `c_111`
finds a different certificate (347 products instead of 267), which would serve equally well.

`generators/cores/kernel.py 10` and `generators/cores/native.py 16` write their files in place, in a second or two. After that
`git status` shows no change.
