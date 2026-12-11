import Results.Two
import Modules.Three.Side
import Modules.Euclidean.Converse

/-!
# Three discs (Zalgaller–Los' 1994)

The proof reduces to *rigid optimal* packings (`Modules.Rigidity`): an optimal packing exists, a disc
of radius `0` can be dropped (then `melissen_two` applies), and an optimal packing with positive radii
is locked and infinitesimally rigid, which forces enough contacts. For three discs the contacts form one
of four patterns (`Modules.Three`):

* A, B: the incircle and two corner discs, compared directly with the chain packings;
* C: the incircle, a corner disc and a disc touching one side (`Packing.area_le_of_caseC`);
* D: three corner discs touching pairwise, which are the Malfatti circles, and Goldberg's theorem.
-/

namespace Malfatti

/-- **Melissen's conjecture for three discs** (Zalgaller–Los' 1994): in every triangle, no three
non-overlapping discs have more total area than the best corner-chain packing (the greedy packing, see
`Definitions.Greedy`). -/
theorem melissen_three : MelissenConjecture 3 :=
  melissen_three_of_caseC melissen_two fun _ _ _ ht _ _ hij hI hj hk =>
    Packing.area_le_of_caseC ht hij hI hj hk

end Malfatti

namespace Malfatti.Statement

/-- **Melissen's conjecture for three discs, Euclidean form** (Zalgaller–Los'): in every triangle `ABC`,
three closed discs with pairwise disjoint interiors have total area at most `π ρ² · greedyValue t 3`, the
area of the best corner-chain packing (the greedy packing, see `Definitions.Greedy`). -/
theorem euclideanMelissen_three : EuclideanMelissen 3 :=
  (euclideanMelissen_iff 3).2 melissen_three

end Malfatti.Statement
