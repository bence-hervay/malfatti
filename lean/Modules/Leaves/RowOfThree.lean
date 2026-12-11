import Modules.CaseTree.Leaves
import Modules.Kill.Separation

/-!
# Leaf `RowOfThree`

Three pairwise touching discs `p, q, w` stand on one side `k` of the triangle. Their touching points on
`k` are pairwise different (two discs on one side with the same touching point would overlap), so one
of them, `m`, lies strictly between the other two along `k`. The outer two discs touch each other, so
together with side `k` they close off the *gap trapezoid* `conv(x₁, c₁, c₃, x₃)` (centres `c₁, c₃` of
the outer discs, `x₁, x₃` their touching points on `k`). This trapezoid meets the boundary of the
triangle only in the segment `[x₁, x₃]` of side `k`, so:

* the middle disc `m` lies in it and touches no side other than `k`;
* a disc `v` touching `m` (other than the outer two) also lies in it, because a touching point on the
  trapezoid's boundary would force nested tangent discs; so `v` touches no side other than `k` either.

The geometry is `Malfatti.Kill.row_of_three` (`Modules/Kill/Separation.lean`, through `Kill.middle_kill` in
`Modules/Kill/Side.lean` and the covered-polygon engine `Kill.Poly` of `Modules/Kill/Region.lean`). It needs only positive
radii, containment and non-overlap; for a rigid optimal packing positive radii are `RigidOptimal.r_pos`.
-/

namespace Malfatti

namespace Four

/-- **Row of three.** In a rigid optimal four-disc packing, if three discs `p, q, w` touch pairwise and
all touch side `k`, the middle one `m` touches no side other than `k`, and so does the fourth disc `v`
whenever it touches `m`. -/
theorem rowOfThree : Leaf.RowOfThree := by
  intro T P hP p q w v k hd tpq tpw tqw sp sq sw
  obtain ⟨hpq, hpw, hpv, hqw, hqv, hwv⟩ := hd
  exact Kill.row_of_three P hP.r_pos hpq hpw hpv hqw hqv hwv tpq tpw tqw sp sq sw

/-- The leaf `Four.Leaf.RowOfThree` holds (alias of `Four.rowOfThree`). -/
theorem Leaf.RowOfThree_holds : Leaf.RowOfThree := rowOfThree

end Four

end Malfatti
