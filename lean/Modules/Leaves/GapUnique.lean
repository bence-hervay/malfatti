import Modules.Leaves.Common
import Modules.Comparison.Config.Side

/-!
# Leaf `GapUnique`

With the incircle `I` and the first chain disc `P₁ = cornerDisc X t²` at corner `X`, a disc standing on a
side `k` through `X` and touching `I` and `P₁` has its position along `k` and its radius fixed
(`Triangle.gap_disc`). Two such discs have the same centre and radius, so they overlap.
-/

namespace Malfatti

namespace Four

open Variational

theorem gapUnique : Leaf.GapUnique := by
  intro T P hP iI iP u w X k huw hk hI hP1 hPI hu huI huP hw hwI hwP
  have hIeq : P.disc iI = Triangle.incircle := T.eq_incircle_of_touches_all hI
  rw [hIeq] at hPI huI hwI
  have hPeq : P.disc iP = T.cornerDisc X (T.t X ^ 2) :=
    T.eq_chain_one X hP1.1 hP1.2 hPI (P.inside _) (P.radius_nonneg _)
  rw [hPeq] at huP hwP
  obtain ⟨su, ru⟩ := T.gap_disc X hk hu huI huP (P.inside u)
  obtain ⟨sw, rw'⟩ := T.gap_disc X hk hw hwI hwP (P.inside w)
  have ht : 0 < 1 + T.t X := by linarith [T.pos X]
  have hr : (P.disc u).r = (P.disc w).r := by
    have h0 : ((P.disc u).r - (P.disc w).r) * (1 + T.t X) ^ 2 = 0 := by linear_combination ru - rw'
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact absurd h (by positivity)
  have hs : T.sidePos X k (P.disc u) = T.sidePos X k (P.disc w) := by
    have h0 : (T.sidePos X k (P.disc u) - T.sidePos X k (P.disc w)) * (1 + T.t X) = 0 := by
      linear_combination su - sw
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have hd := T.dist_sq_of_touchesSide X hu hw
  rw [hr, hs, sub_self, sub_self] at hd
  have hno := P.noOverlap huw
  unfold Disc.NoOverlap at hno
  have := hP.r_pos w
  nlinarith

end Four

end Malfatti
