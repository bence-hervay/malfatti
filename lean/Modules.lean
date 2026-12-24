import Modules.Basic.Chain
import Modules.Basic.Disc
import Modules.Basic.Greedy
import Modules.Basic.Incircle
import Modules.Basic.Triangle
import Modules.Euclidean.Bridge
import Modules.Euclidean.Converse
import Modules.Euclidean.Greedy
import Modules.Euclidean.Hull
import Modules.Euclidean.Inradius
import Modules.Euclidean.NormalForm
import Modules.Euclidean.Plane
import Modules.Euclidean.Realize
import Modules.Euclidean.Trig
import Modules.Euclidean.Volume
import Modules.Two.Separation
import Modules.Two.TwoDiscs
import Modules.Rigidity.CornerDiscs
import Modules.Rigidity.CornerRegion
import Modules.Rigidity.Count
import Modules.Rigidity.Existence
import Modules.Rigidity.Flex
import Modules.Rigidity.Locked
import Modules.Rigidity.Locking
import Modules.Rigidity.Reduce
import Modules.Comparison.Basic
import Modules.Comparison.ChainCerts.a_111
import Modules.Comparison.ChainCerts.a_210
import Modules.Comparison.ChainCerts.a_210_part0
import Modules.Comparison.ChainCerts.a_210_part1
import Modules.Comparison.ChainCerts.a_210_part2
import Modules.Comparison.ChainCerts.a_210_part3
import Modules.Comparison.ChainCerts.b_111
import Modules.Comparison.ChainCerts.b_210
import Modules.Comparison.ChainCerts.b_210_part0
import Modules.Comparison.ChainCerts.b_210_part1
import Modules.Comparison.ChainCerts.b_210_part2
import Modules.Comparison.ChainCerts.b_210_part3
import Modules.Comparison.ChainCerts.c_111
import Modules.Comparison.Config.Apex
import Modules.Comparison.Config.ApexBox
import Modules.Comparison.Config.ApexCert.Part00
import Modules.Comparison.Config.ApexCert.Part01
import Modules.Comparison.Config.ApexCert.Part02
import Modules.Comparison.Config.ApexCert.Part03
import Modules.Comparison.Config.ApexCert.Part04
import Modules.Comparison.Config.ApexCert.Part05
import Modules.Comparison.Config.ApexCert.Part06
import Modules.Comparison.Config.ApexCert.Top
import Modules.Comparison.Config.ApexCheck
import Modules.Comparison.Config.Cert4012
import Modules.Comparison.Config.CornerMalfatti
import Modules.Comparison.Config.Descartes
import Modules.Comparison.Config.MalfattiPlus
import Modules.Comparison.Config.Side
import Modules.Comparison.Config.Stacked
import Modules.Comparison.GapCerts.gap
import Modules.Comparison.GapCerts.gap_part0
import Modules.Comparison.GapCerts.gap_part1
import Modules.Comparison.GapCerts.gap_part2
import Modules.Comparison.Goldberg
import Modules.Comparison.GreedyFour
import Modules.Comparison.GreedyThree
import Modules.Comparison.IncircleGapCorner
import Modules.Comparison.IntersticeCerts.interstice
import Modules.Comparison.IntersticeCerts.interstice_part0
import Modules.Comparison.IntersticeCerts.interstice_part1
import Modules.Comparison.IntersticeCerts.interstice_part2
import Modules.Comparison.IntersticeCerts.interstice_part3
import Modules.Comparison.IntersticeCerts.interstice_part4
import Modules.Comparison.IntersticeCerts.interstice_part5
import Modules.Comparison.IntersticeCerts.interstice_part6
import Modules.Comparison.IntersticeCerts.interstice_part7
import Modules.Comparison.IntersticeCerts.interstice_part8
import Modules.Comparison.MalfattiChain
import Modules.Comparison.MalfattiChainCerts
import Modules.Comparison.MalfattiGap
import Modules.Comparison.MalfattiGapCerts
import Modules.Comparison.MalfattiInterstice
import Modules.Comparison.MalfattiIntersticeCerts
import Modules.Comparison.MalfattiUnique
import Modules.Comparison.StackedIncircle
import Modules.Three.Cases
import Modules.Three.Cone
import Modules.Three.Corner
import Modules.Three.IncircleBranch
import Modules.Three.Patterns
import Modules.Three.Side
import Modules.CaseTree.Bridge
import Modules.CaseTree.CertTable
import Modules.CaseTree.Classify
import Modules.CaseTree.Decode
import Modules.CaseTree.Leaves
import Modules.CaseTree.Main
import Modules.CaseTree.Pattern
import Modules.Kill.Basic
import Modules.Kill.Cell
import Modules.Kill.Corner
import Modules.Kill.Incircle
import Modules.Kill.Interstice
import Modules.Kill.Leaves
import Modules.Kill.Region
import Modules.Kill.Separation
import Modules.Kill.Side
import Modules.Leaves.Apex4042
import Modules.Leaves.ChainIncircle
import Modules.Leaves.Common
import Modules.Leaves.CornerMalfatti4012
import Modules.Leaves.GapUnique
import Modules.Leaves.MalfattiChain4040
import Modules.Leaves.MalfattiGap4041
import Modules.Leaves.MalfattiInterstice4043
import Modules.Leaves.MalfattiSeparates
import Modules.Leaves.MalfattiTriple
import Modules.Leaves.RowOfThree
import Modules.Leaves.Stacked4001
import Modules.Leaves.Stacked4002
import Modules.Leaves.Stacked4004
import Modules.Leaves.Stacked4005
import Modules.Leaves.Stacked4006
import Modules.Leaves.Stacked4007
import Modules.Leaves.Stacked4008
import Modules.General.Bounds
import Modules.General.CellSound
import Modules.General.Certs.N1.All
import Modules.General.Certs.N2.All
import Modules.General.Certs.N3.All
import Modules.General.Certs.N4.All
import Modules.General.Certs.N5.All
import Modules.General.Checker
import Modules.General.CheckerSound
import Modules.General.Compile
import Modules.General.ContactDrawing
import Modules.General.ContactFull
import Modules.General.Drawing
import Modules.General.Enumerate
import Modules.General.FrameExists
import Modules.General.Gasket
import Modules.General.GasketLabels
import Modules.General.GasketTree
import Modules.General.Gauge
import Modules.General.Graph
import Modules.General.GraphData
import Modules.General.GreedySequence
import Modules.General.Main
import Modules.General.MaxPrinciple
import Modules.General.Model
import Modules.General.Pieces
import Modules.General.Reduction
import Modules.General.Rotation
import Modules.General.Search
import Modules.General.TableBounds
import Modules.General.TableData
import Modules.General.Tables
import Modules.General.Triangulation
import Modules.Cores.Assemble
import Modules.Cores.Bounds
import Modules.Cores.Complete
import Modules.Cores.Contact
import Modules.Cores.Core
import Modules.Cores.Corner
import Modules.Cores.Defs
import Modules.Cores.Dissection
import Modules.Cores.Dual
import Modules.Cores.Embed
import Modules.Cores.Exchange
import Modules.Cores.Fill
import Modules.Cores.GrowSound
import Modules.Cores.GrowSound2
import Modules.Cores.Homology
import Modules.Cores.Jordan
import Modules.Cores.Main
import Modules.Cores.Mean
import Modules.Cores.Normal
import Modules.Cores.Overlap
import Modules.Cores.Packed.Areas
import Modules.Cores.Packed.Checks
import Modules.Cores.Packed.Contacts
import Modules.Cores.Packed.Digits
import Modules.Cores.Packed.Grow
import Modules.Cores.Packed.Main
import Modules.Cores.Packed.Shapes
import Modules.Cores.Packed.Walk
import Modules.Cores.Packed.Win
import Modules.Cores.Pieces
import Modules.Cores.Reduction
import Modules.Cores.Regions
import Modules.Cores.Run
import Modules.Cores.Search
import Modules.Cores.Separation
import Modules.Cores.ShapeSound
import Modules.Cores.Similarity
import Modules.Cores.Surface
import Modules.Cores.TableSound
import Modules.Cores.Walk
import Modules.Cores.WinSound

/-!
# Modules

The proof machinery, by topic. The namespaces (`Malfatti`, `Malfatti.Variational`, `Malfatti.Rigid`,
`Malfatti.Recursion`, `Malfatti.Four`, `Malfatti.Kill`, `Malfatti.Config`, …) record where a lemma was
first written; the directories below say what it is for.

*Contact types.* Docstrings name arrangements of discs by contact types `n.xx` or `n.xxx` (`3.01` … `3.06`,
`4.001` … `4.043`; `n` is the number of discs). A contact type is a contact pattern (which disc touches
which side and which other disc) up to relabelling the sides and the discs. A pattern is written as in
`0:AB 1:A 2:ABC 3:A / 01,02,03,12,13`: disc `0` touches the sides `A` and `B`, disc `2` touches all three
(it is the incircle), and the disc pairs `01`, `02`, … touch. The labels come from the classification of
contact patterns made while the proof was developed. The file `data/contact_classes.tsv` at the root of
the repository lists the rigid contact types under these labels, each with a contact pattern (the same one
where a docstring here writes it out), and `figures/contact-graphs-n*.png` draws them; `3.04` and `3.05`,
named in `Modules.Three.IncircleBranch`, are flexible and not in that list. The labels are names only:
each file states the arrangement it treats, and the table in `Modules.CaseTree.Leaves` lists which leaf of
the `n = 4` case tree handles which four-disc type.

* `Modules.Basic`: lemmas about the notions of `Definitions`: the side normals, discs, the incircle is
  the largest disc, corner chains and chain packings, the greedy value `greedyArea`.
* `Modules.Euclidean`: the bridge between `Definitions.Euclidean` (Mathlib's Euclidean plane) and the
  normal form, `Statement.euclideanMelissen_iff`, `Statement.exists_greedy_euclidean`, and the statement
  for Lebesgue measure, `Statement.volume_iUnion_le_of_euclideanMelissen`.
* `Modules.Two`: the separation argument for two discs.
* `Modules.Rigidity`: existence of optimal packings, locking, infinitesimal rigidity, contact counts,
  and the reduction to rigid optimal packings (`melissen_succ_of_rigid`).
* `Modules.Comparison`: comparisons with the greedy value: chain allocations, the gap disc, Goldberg's
  theorem (the Malfatti circles are never optimal), and the configuration types of four discs with their
  polynomial certificates.
* `Modules.Three`: the contact patterns of three discs.
* `Modules.CaseTree`: the `n = 4` case tree: contact patterns, the kernel enumeration `Four.classify`,
  and `Four.melissen_four_of_leaves`.
* `Modules.Kill`: the kill leaves, contact patterns of four discs that cannot occur.
* `Modules.Leaves`: the compare leaves, and the leaf statements proved from `Modules.Kill`.
* `Modules.General`: the general method, for any number of discs. In the order of the proof:
  * `Gauge`, `Rotation`, `FrameExists`, `Drawing`, `ContactDrawing`, `ContactFull`, `Triangulation`: the contact graph of
    an optimal packing is a triangulation of the triangle of the three sides.
  * `Model`, `Search`, `Graph`, `Compile`: the equations between the radii and the angles, and the search that lists all
    triangulations. `Pieces`: this search can be checked in parts.
  * `GreedySequence`, `GasketTree`, `GasketLabels`, `Gasket`: discs inserted one after the other in gaps are discs of the
    Apollonian gasket, and no gasket discs are better than the greedy ones.
  * `Reduction`, `Main`: what remains to be computed for a given number of discs.
  * `GraphData`, `TableData`, `Checker`, `Enumerate`: what the kernel computes, without Mathlib. The proof that the checker
    is correct: `Bounds`, `Tables`, `TableBounds`, `MaxPrinciple`, `CellSound`, `CheckerSound`.
  * `Certs`: the certificates, generated by `generators/general/gen_certs.py`.
* `Modules.Cores`: the second general method, for up to ten discs with the kernel (`Ten.lean`) and up to sixteen with
  `native_decide` (`Sixteen.lean`). `Defs` has the statements that the parts share. In the order of the proof:
  * `Homology`, `Surface`, `Jordan`, `Regions`, `Dissection`, `Search`, `Complete`, `Pieces`: a triangulation that is not
    stacked has a core in some region, and the search finds all cores.
  * `Overlap`, `Fill`, `Core`, `Dual`, `Separation`, `Contact`, `Similarity`, `Corner`, `Normal`, `Exchange`, `Reduction`:
    overlapping discs bound an optimal packing, and a core that loses is not in one.
  * `Mean`, `Bounds`, `ShapeSound`, `TableSound`, `GrowSound`, `GrowSound2`, `WinSound`, `Walk`, `Assemble`, `Embed`: the
    check in `Checker` is correct. `Packed`: the same for the check in `Packed`, which is made for the kernel.
  * `Main`, `Run`: what remains to be computed for a given number of discs.
-/
