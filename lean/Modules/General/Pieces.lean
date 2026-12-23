import Modules.General.Reduction
import Modules.General.CheckerSound

/-!
# The list of triangulations, in pieces

For six discs one computation that runs through all triangulations takes too much memory. So the search is cut after
`d` steps: `cut n d` lists the states that are reached, and `piece n d a m graphs` continues the search from the states
number `a, …, a + m - 1`, where every triangulation has to be stacked or in `graphs`. The kernel checks one piece after
the other, and each piece only looks through its own graphs.

`gasket_of_checked`: if the pieces cover all states and their graphs lose, all discs of an optimal packing are discs of
the gasket.
-/

namespace Malfatti

namespace Search

lemma search_mono {n : ℕ} {leaf leaf' : Faces → Bool} (h : ∀ th, leaf th = true → leaf' th = true) :
    ∀ f k th todo, search n leaf f k th todo = true → search n leaf' f k th todo = true
  | 0, _, _, _, hs => by simp [search] at hs
  | _ + 1, k, th, [], hs => by
    simp only [search, Bool.or_eq_true] at hs ⊢
    exact hs.imp_right (h th)
  | f + 1, k, th, (u, v) :: todo, hs => by
    simp only [search, List.all_eq_true, Bool.or_eq_true] at hs ⊢
    exact fun w hw => (hs w hw).imp_right (search_mono h f _ _ _)

/-- If the search succeeds from all states after `d` steps, it succeeds. -/
lemma search_of_cut {n : ℕ} {leaf : Faces → Bool} {f : ℕ} : ∀ d k th todo,
    (∀ s ∈ cut n d k th todo, search n leaf f s.1 s.2.1 s.2.2 = true) → search n leaf (f + d) k th todo = true
  | 0, k, th, todo, h => h (k, th, todo) (by simp [cut])
  | d + 1, k, th, [], h => by
    have h1 := h (k, th, []) (by simp [cut])
    cases f with
    | zero => simp [search] at h1
    | succ f => simpa only [search] using h1
  | d + 1, k, th, (u, v) :: todo, h => by
    rw [← Nat.add_assoc, search, List.all_eq_true]
    intro w hw
    rw [Bool.or_eq_true]
    refine (Bool.eq_false_or_eq_true _).imp_right fun hc => search_of_cut d _ _ _ fun s hs => h s ?_
    rw [cut, List.mem_flatMap]
    exact ⟨w, hw, by rw [hc]; exact hs⟩

lemma leafOk_mono {n : ℕ} {gs hs : List Graph} (h : gs ⊆ hs) (th : Faces) (hl : leafOk n gs th = true) :
    leafOk n hs th = true := by
  simp only [leafOk, Bool.or_eq_true, List.any_eq_true] at hl ⊢
  exact hl.imp_right fun ⟨G, hG, hc⟩ => ⟨G, h hG, hc⟩

end Search

open Search

/-- From state number `a` on, every triangulation is stacked or loses. -/
def Checked (n d a : ℕ) : Prop :=
  ∃ graphs : List Graph, (∀ G ∈ graphs, G.Loses n) ∧
    ∀ s ∈ (cuts n d).drop a, search n (leafOk n graphs) (3 * n + 4 - d) s.1 s.2.1 s.2.2 = true

/-- After the last state nothing is left to check. -/
lemma checked_nil {n d a : ℕ} (h : Nat.ble (cuts n d).length a = true) : Checked n d a :=
  ⟨[], by simp, by rw [List.drop_eq_nil_of_le (Nat.le_of_ble_eq_true h)]; simp⟩

/-- One more piece. -/
lemma checked_cons {n d a m : ℕ} {graphs : List Graph} (h : piece n d a m graphs = true)
    (hG : ∀ G ∈ graphs, G.Loses n) (hr : Checked n d (a + m)) : Checked n d a := by
  obtain ⟨gs, hgs, hs⟩ := hr
  refine ⟨graphs ++ gs, fun G hm => (List.mem_append.1 hm).elim (hG G) (hgs G), fun s hm => ?_⟩
  rw [← List.take_append_drop m ((cuts n d).drop a), List.drop_drop, List.mem_append] at hm
  rcases hm with hm | hm
  · exact search_mono (leafOk_mono (List.subset_append_left _ _)) _ _ _ _ (List.all_eq_true.1 h s hm)
  · exact search_mono (leafOk_mono (List.subset_append_right _ _)) _ _ _ _ (hs s hm)

/-- **If the pieces cover all triangulations, all discs of an optimal packing are gasket discs.** -/
theorem gasket_of_checked {n d : ℕ} (hd : d ≤ 3 * n + 4) (h : Checked n d 0) : OptimalInGasket n := by
  obtain ⟨gs, hgs, hs⟩ := h
  refine gasket_of_run (graphs := gs) ?_ hgs
  rw [List.drop_zero] at hs
  have := search_of_cut d 0 [] [(0, 1), (1, 2), (2, 0)] hs
  rwa [Nat.sub_add_cancel hd] at this

end Malfatti
