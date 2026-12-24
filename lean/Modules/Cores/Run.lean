import Checker.Propose
import Modules.Cores.Main

/-!
# From a run of the checker to `AllPass`

`pass` checks a core with proposals that it computes itself. It is right whatever the proposals are, because all of them go through `checkCore`.
-/

namespace Malfatti

namespace Cores

open Check Propose

variable {K : Kind} {n k : ℕ}

lemma passes_of_prove {ps : List Plan} {L : Leaf} (h : prove K n (tables K n ps) L = true) : Passes K n L := by
  simp only [prove, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨_, f, _, h⟩
  · exact ⟨_, _, _, ps, _, _, _, h⟩
  · exact ⟨_, _, _, ps, _, _, _, h⟩

lemma passes_of_pass {ps : List Plan} {L : Leaf} (h : pass K n (tables K n ps) L = true) : Passes K n L := by
  rw [pass, Bool.or_eq_true] at h
  rcases h with h | h
  · exact passes_of_prove h
  · exact ⟨_, _, _, _, _, _, _, h⟩

/-- All cores with `k` discs in one run. -/
theorem allPass_of_every {depth : ℕ} (h : every k (pass K n (roots K n depth)) 0 (Enumerate.start k) = true) : AllPass K n k :=
  forall_leaves_of_every (fun _ hL => passes_of_pass hL) h

/-- The end of a run: there are no more states. (`Nat.ble` instead of `≤` would make Lean count them again at every use.) -/
theorem allPass_end {d a : ℕ} (h : (cuts k d).length ≤ a) : Checked (Passes K n) k d a := checked_nil (Nat.ble_eq_true_of_le h)

/-- One more unit of a run. -/
theorem allPass_cons {depth d a m : ℕ} (h : piece k (pass K n (roots K n depth)) d a m = true) (hr : Checked (Passes K n) k d (a + m)) : Checked (Passes K n) k d a :=
  checked_cons (fun _ hL => passes_of_pass hL) h hr

end Cores

end Malfatti
