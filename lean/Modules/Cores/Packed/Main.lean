import Modules.Cores.Main
import Modules.Cores.Packed.Walk
import Packed.Prove

/-!
# From the theorems of the kernel to `AllLose`

`N<n>/` has three kinds of theorems, all of them proved by evaluation in the kernel: the tables are literals, the states of the search are literals, and there is a certificate for every core.
-/

namespace Malfatti

namespace Cores

namespace Packed

variable {K : Kind} {n k d : ℕ} {ps : List Check.Plan} {roots : List Root}

lemma loses_of_beaten (hk : k ≤ n) (ht : (Check.tables K n ps).map (root k) = roots) {L : Leaf} (hL : L.k = k) (h : Beaten K roots L) : Loses K n L := by
  obtain ⟨P, h⟩ := h
  subst hL ht
  exact fun _ _ _ _ _ _ _ hM hV => checkCore_sound hk h hM hV

/-- **All cores with `k` discs lose**, if there are certificates for all states of the search. -/
theorem allLose_of_states (hk : k ≤ n) (ht : (Check.tables K n ps).map (root k) = roots) {states : List State} (hs : cuts k d = states) (h : StatesBeaten K roots k d states) : AllLose K n k := by
  intro L hL
  have hL' := hL
  rw [leaves_eq_cuts k d, List.mem_flatMap, hs] at hL'
  obtain ⟨s, hs, hL'⟩ := hL'
  exact loses_of_beaten hk ht (leaves_k hL) (h s hs L hL')

end Packed

end Cores

end Malfatti
