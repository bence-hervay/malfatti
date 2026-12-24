import Modules.Cores.Complete
import Modules.Cores.Embed
import Modules.Cores.Pieces
import Modules.Cores.Reduction
import Modules.General.Main

/-!
# Greedy is optimal if all cores lose

`optimalInGasket_of_allLose` puts the three parts together: the geometry (`optimalInGasket_of_loses`), the list of the cores (`complete_leaves`) and the check of a core (`Loses`, from `Check.checkCore_sound` or `Packed.checkCore_sound`).
What is left for a number `n` of discs is a computation: every core with `k` discs passes the check for the triangle (`k ≤ n`), the corner (`k ≤ n - 1`) and the gap (`k ≤ n - 2`).
-/

namespace Malfatti

namespace Cores

open Check

/-- The core `L` loses against greedy in every region of the kind `K`, with up to `n` discs altogether. `Check.Model` and `Check.View` say what a region of this kind is. -/
def Loses (K : Kind) (n : ℕ) (L : Leaf) : Prop :=
  ∀ (p q : ℝ) (R : List ℝ → Prop) (ρ : Label → ℝ) (t : ℕ → ℝ) (v : Fin 3 → LVec) (emb : ℝ → ℝ → ℝ → Disc), Check.Model K p q R ρ t → Check.View K p q v emb → ∀ N, L.k ≤ N → N ≤ n → LosesIn v R L N

/-- All cores with `k` discs lose. -/
def AllLose (K : Kind) (n k : ℕ) : Prop := ∀ L ∈ leaves k, Loses K n L

/-- The core `L` passes the check for the region `K` with up to `n` discs, with some table and some proposals. -/
def Passes (K : Kind) (n : ℕ) (L : Leaf) : Prop :=
  ∃ (σ : Type) (eager : Bool) (src : Job → Source σ Discs) (ps : List Plan) (F : List Tree) (m : ℕ) (b : Job → List (Begin σ Discs)), checkCore eager src K n (tables K n ps) L F m b = true

/-- All cores with `k` discs pass the check. -/
def AllPass (K : Kind) (n k : ℕ) : Prop := ∀ L ∈ leaves k, Passes K n L

lemma Passes.loses {K : Kind} {n : ℕ} {L : Leaf} (h : Passes K n L) : Loses K n L := fun _ _ _ _ _ _ _ hM hV => by
  obtain ⟨σ, eager, src, ps, F, m, b, h⟩ := h
  exact checkCore_sound h hM hV

lemma run_k (k : ℕ) : ∀ (f : ℕ) (s : State), ∀ L ∈ Enumerate.run k f s, L.k = k
  | 0, _, L, h => by simp [Enumerate.run] at h
  | f + 1, s, L, h => by
    rw [Enumerate.run] at h
    split at h
    · cases hb : Nat.beq s.next (k + 3)
      · rw [hb] at h; simp at h
      · rw [hb] at h
        obtain rfl := List.mem_singleton.1 h
        rfl
    · obtain ⟨t, _, ht⟩ := List.mem_flatMap.1 h
      exact run_k k f t L ht

lemma leaves_k {k : ℕ} {L : Leaf} (h : L ∈ leaves k) : L.k = k := run_k k _ _ L h

/-- **All discs of an optimal packing are discs of the gasket**, if all cores lose. -/
theorem optimalInGasket_of_allLose {n : ℕ} (hT : ∀ k, 3 ≤ k → k ≤ n → AllLose .triangle n k) (hC : ∀ k, 3 ≤ k → k + 1 ≤ n → AllLose .corner (n - 1) k)
    (hG : ∀ k, 3 ≤ k → k + 2 ≤ n → AllLose .gap (n - 2) k) : ∀ m ≤ n, OptimalInGasket m := by
  refine optimalInGasket_of_loses complete_leaves ?_ ?_ ?_
  · intro k N hk hkN hN L hL T h02 h21
    exact hT k hk (hkN.trans hN) L hL _ _ _ _ _ _ _ (triangle_model T h02 h21) (triangle_view T) N ((leaves_k hL).trans_le hkN) hN
  · intro k N hk hkN hN L hL T
    exact hC k hk (by omega) L hL _ _ _ _ _ _ _ (corner_model T) (corner_view (T.t 0)) N ((leaves_k hL).trans_le hkN) (by omega)
  · intro k N hk hkN hN L hL x s hs
    exact hG k hk (by omega) L hL _ _ _ _ _ _ _ (gap_model hs) (gap_view hs) N ((leaves_k hL).trans_le hkN) (by omega)

/-- **Greedy is optimal**, if all cores lose. -/
theorem greedyIsOptimal_of_allLose {n : ℕ} (hT : ∀ k, 3 ≤ k → k ≤ n → AllLose .triangle n k) (hC : ∀ k, 3 ≤ k → k + 1 ≤ n → AllLose .corner (n - 1) k)
    (hG : ∀ k, 3 ≤ k → k + 2 ≤ n → AllLose .gap (n - 2) k) {m : ℕ} (hm : m ≤ n) : Statement.GreedyIsOptimal m :=
  greedyIsOptimal_of_gasket (optimalInGasket_of_allLose hT hC hG) hm

theorem optimalInGasket_of_passes {n : ℕ} (hT : ∀ k, 3 ≤ k → k ≤ n → AllPass .triangle n k) (hC : ∀ k, 3 ≤ k → k + 1 ≤ n → AllPass .corner (n - 1) k)
    (hG : ∀ k, 3 ≤ k → k + 2 ≤ n → AllPass .gap (n - 2) k) : ∀ m ≤ n, OptimalInGasket m :=
  optimalInGasket_of_allLose (fun k h h' L hL => (hT k h h' L hL).loses) (fun k h h' L hL => (hC k h h' L hL).loses) (fun k h h' L hL => (hG k h h' L hL).loses)

/-- **Greedy is optimal**, if all cores pass the check. -/
theorem greedyIsOptimal_of_passes {n : ℕ} (hT : ∀ k, 3 ≤ k → k ≤ n → AllPass .triangle n k) (hC : ∀ k, 3 ≤ k → k + 1 ≤ n → AllPass .corner (n - 1) k)
    (hG : ∀ k, 3 ≤ k → k + 2 ≤ n → AllPass .gap (n - 2) k) {m : ℕ} (hm : m ≤ n) : Statement.GreedyIsOptimal m :=
  greedyIsOptimal_of_gasket (optimalInGasket_of_passes hT hC hG) hm

end Cores

end Malfatti
