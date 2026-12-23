import Modules.General.Search
import Modules.General.Graph

/-!
# From the faces to the equations

`compile n th` turns the faces found by the search into the node list of a `Graph`. `Search.State.solves` proves that
the labels of the model solve the equations of this graph.
-/

namespace Malfatti

open Real Search

namespace Search

lemma idx_spec {l : Faces} {t : ℕ × ℕ × ℕ} (h : t ∈ l) : l.getD (idx l t) (0, 0, 0) = t := by
  induction l with
  | nil => simp at h
  | cons s l ih =>
    simp only [idx]
    by_cases hc : (Nat.beq s.1 t.1 && Nat.beq s.2.1 t.2.1 && Nat.beq s.2.2 t.2.2) = true
    · rw [hc, Bool.cond_true]
      simp only [Bool.and_eq_true, beq_iff] at hc
      exact Prod.ext hc.1.1 (Prod.ext hc.1.2 hc.2)
    · have hne : t ≠ s := by rintro rfl; simp [Nat.beq_refl] at hc
      rw [Bool.not_eq_true] at hc
      rw [hc, Bool.cond_false, List.getD_cons_succ]
      exact ih ((List.mem_cons.1 h).resolve_left hne)

end Search

/-- If `a b c = a + b + c` for positive numbers, the arctangents add up to `π`. -/
lemma arctan_triple {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a * b * c = a + b + c) :
    arctan a + arctan b + arctan c = π := by
  have hab : 1 < a * b := by
    by_contra hle
    push Not at hle
    have := mul_le_mul_of_nonneg_right hle hc.le
    nlinarith
  rw [arctan_add_eq_add_pi hab ha]
  have e : (a + b) / (1 - a * b) = -c := by
    rw [div_eq_iff (by linarith)]; linear_combination -h
  rw [e, arctan_neg]; ring

/-- The number `R` of a triple face: `R / r` is the tangent of the half-angle. -/
noncomputable def faceR (a b c : ℝ) : ℝ := √(a * b * c / (a + b + c))

lemma faceR_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < faceR a b c := by
  unfold faceR; positivity

lemma faceR_rot (a b c : ℝ) : faceR b c a = faceR a b c := by
  unfold faceR; congr 1; ring

lemma arctan_faceR {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    arctan (a / faceR a b c) + arctan (b / faceR a b c) + arctan (c / faceR a b c) = π := by
  have hR := faceR_pos ha hb hc
  refine arctan_triple (by positivity) (by positivity) (by positivity) ?_
  have h2 : faceR a b c ^ 2 = a * b * c / (a + b + c) := Real.sq_sqrt (by positivity)
  field_simp
  rw [h2]; field_simp

lemma exp_half_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : exp (log a / 2 - log b / 2) = √(a / b) := by
  rw [← sub_div, ← log_div ha.ne' hb.ne', exp_half, exp_log (by positivity)]

lemma exp_two_half_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : exp (2 * (log a / 2 - log b / 2)) = a / b := by
  rw [show 2 * (log a / 2 - log b / 2) = log a - log b by ring, ← log_div ha.ne' hb.ne', exp_log (by positivity)]

variable {n : ℕ} {φ : Fin 3 → ℝ} {r : Fin n → ℝ}

/-- The radius of a node; sides do not matter. -/
def rad (r : Fin n → ℝ) : Node n → ℝ
  | .inl _ => 1
  | .inr i => r i

/-- The labels of the nodes of the compiled graph. -/
noncomputable def label (r : Fin n → ℝ) (f : ℕ → Node n) (th : Faces) (x : ℕ) : ℝ :=
  if x < n then log (rad r (f (x + 3))) / 2
  else (fun t : ℕ × ℕ × ℕ => log (faceR (rad r (f t.1)) (rad r (f t.2.1)) (rad r (f t.2.2))) / 2)
    ((tris th).getD (x - n) (0, 0, 0))

namespace Search.State

variable {M : Model n φ r} {f : ℕ → Node n} {th : Faces}

lemma rad_pos (hr : ∀ i, 0 < r i) (v : Node n) : 0 < rad r v := by
  rcases v with s | i
  · exact one_pos
  · exact hr i

/-- Names from `3` on are discs. -/
lemma disc' (S : State M f n th []) {a : ℕ} (h3 : 3 ≤ a) (h : a < n + 3) : ∃ i, f a = .inr i := by
  rcases S.name h with ⟨s, e, -⟩ | ⟨-, h⟩
  · have := s.2; omega
  · exact h

/-- The faces at a disc `v`, as pairs of nodes. -/
lemma sum_faces (S : State M f n th []) {v : ℕ} {i : Fin n} (hv : f v = .inr i) (hv3 : v < n + 3) :
    ((facesAt th v).map fun t => half φ r i (f t.2.1) (f t.2.2)).sum = π := by
  classical
  have hmem : ∀ {t}, t ∈ facesAt th v ↔ t ∈ th ∧ t.1 = v := by
    intro t; simp only [facesAt, List.mem_filter, beq_iff]
  have hnotside : ∀ s : Fin 3, f v ≠ .inl s := fun s e => by rw [hv] at e; exact absurd e (by simp)
  let g : ℕ × ℕ × ℕ → Node n × Node n := fun t => (f t.2.1, f t.2.2)
  -- different faces at `v` have different first nodes
  have hinj : ∀ t ∈ facesAt th v, ∀ t' ∈ facesAt th v, g t = g t' → t = t' := by
    rintro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ ht' e
    obtain ⟨h1, rfl⟩ := hmem.1 ht
    obtain ⟨h2, h3⟩ := hmem.1 ht'
    simp only at h3; subst h3
    have e1 := S.inj b (S.lt' h1).2.1 b' (S.lt' h2).2.1 (congrArg Prod.fst e)
    have e2 := S.inj c (S.lt' h1).2.2 c' (S.lt' h2).2.2 (congrArg Prod.snd e)
    rw [e1, e2]
  have hnod : (facesAt th v).Nodup := by
    have := (List.nodup_append.1 S.nodup).1
    exact (List.Nodup.of_map _ this).filter _
  have hsum : ((facesAt th v).map fun t => half φ r i (f t.2.1) (f t.2.2)).sum
      = ∑ p ∈ (facesAt th v).toFinset.image g, half φ r i p.1 p.2 := by
    rw [Finset.sum_image fun t ht t' ht' e => hinj t (List.mem_toFinset.1 ht) t' (List.mem_toFinset.1 ht') e,
      List.sum_toFinset _ hnod]
  rw [hsum]
  have hout : ∀ {a}, a < n + 3 → isOut v a = false ∧ isOut a v = false := fun {a} ha => by
    constructor
    · by_contra h
      obtain ⟨s, h1, -⟩ := (S.out_iff hv3 ha).1 ((Bool.not_eq_false _).mp h)
      exact hnotside _ h1
    · by_contra h
      obtain ⟨s, -, h1⟩ := (S.out_iff ha hv3).1 ((Bool.not_eq_false _).mp h)
      exact hnotside _ h1
  have hrev : ∀ {a b c}, (a, b, c) ∈ th → isOut b a = false → ∃ x, (b, a, x) ∈ th := fun h ho => by
    rcases S.closed h with h | h | h
    · rw [ho] at h; exact absurd h (by simp)
    · exact h
    · simp at h
  refine M.angles i _ ?_ ?_ ?_ ?_
  · obtain ⟨a, b, c, h, hb⟩ := S.reached i
    obtain rfl := S.inj b (S.lt' h).2.1 v hv3 (hb.trans hv.symm)
    exact ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.2 (hmem.2 ⟨S.cyc h, rfl⟩))⟩
  · intro p hp
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h, rfl⟩ := hmem.1 (List.mem_toFinset.1 ht)
    rw [← hv]; exact S.face h
  · intro p hp
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h, rfl⟩ := hmem.1 (List.mem_toFinset.1 ht)
    obtain ⟨x, hx⟩ := hrev (S.cyc (S.cyc h)) (hout (S.lt' h).2.2).1
    exact ⟨g (_, c, x), Finset.mem_image_of_mem _ (List.mem_toFinset.2 (hmem.2 ⟨hx, rfl⟩)), rfl⟩
  · intro p hp
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h, rfl⟩ := hmem.1 (List.mem_toFinset.1 ht)
    obtain ⟨x, hx⟩ := hrev h (hout (S.lt' h).2.1).2
    exact ⟨g (_, x, b), Finset.mem_image_of_mem _ (List.mem_toFinset.2 (hmem.2 ⟨S.cyc hx, rfl⟩)), rfl⟩

lemma mem_tris {t : ℕ × ℕ × ℕ} : t ∈ tris th ↔ t ∈ th ∧ 3 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.1 < t.2.2 := by
  simp only [tris, List.mem_filter, Bool.and_eq_true, blt_iff, and_assoc]
  exact and_congr_right fun _ => and_congr_left fun _ => ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-- A face with three discs is in the list `tris`, after a rotation; `faceR` does not change. -/
lemma rotMin_spec (S : State M f n th []) {t : ℕ × ℕ × ℕ} (ht : t ∈ th) (h1 : 3 ≤ t.1) (h2 : 3 ≤ t.2.1)
    (h3 : 3 ≤ t.2.2) : rotMin t ∈ tris th ∧
      faceR (rad r (f (rotMin t).1)) (rad r (f (rotMin t).2.1)) (rad r (f (rotMin t).2.2))
        = faceR (rad r (f t.1)) (rad r (f t.2.1)) (rad r (f t.2.2)) := by
  obtain ⟨a, b, c⟩ := t
  simp only at h1 h2 h3
  have hF := S.face ht
  have hab : a ≠ b := fun e => M.ne (M.adj hF) (by rw [e])
  have hbc : b ≠ c := fun e => M.ne (M.adj (M.cyc hF)) (by rw [e])
  have hca : c ≠ a := fun e => M.ne (M.adj (M.cyc (M.cyc hF))) (by rw [e])
  unfold rotMin
  by_cases c1 : a < b ∧ a < c
  · have : (Nat.blt a b && Nat.blt a c) = true := by simp only [Bool.and_eq_true, blt_iff]; exact c1
    simp only [this, Bool.cond_true]
    exact ⟨mem_tris.2 ⟨ht, h1, c1⟩, trivial⟩
  · have e1 : (Nat.blt a b && Nat.blt a c) = false := by
      rw [Bool.eq_false_iff]; simp only [ne_eq, Bool.and_eq_true, blt_iff]; exact c1
    by_cases c2 : b < a ∧ b < c
    · have : (Nat.blt b a && Nat.blt b c) = true := by simp only [Bool.and_eq_true, blt_iff]; exact c2
      simp only [e1, this, Bool.cond_true, Bool.cond_false]
      exact ⟨mem_tris.2 ⟨S.cyc ht, h2, c2.2, c2.1⟩, faceR_rot _ _ _⟩
    · have e2 : (Nat.blt b a && Nat.blt b c) = false := by
        rw [Bool.eq_false_iff]; simp only [ne_eq, Bool.and_eq_true, blt_iff]; exact c2
      simp only [e1, e2, Bool.cond_false]
      refine ⟨mem_tris.2 ⟨S.cyc (S.cyc ht), h3, ?_, ?_⟩, by rw [← faceR_rot, ← faceR_rot]⟩ <;> simp only <;> omega

lemma label_disc {x : ℕ} (hx : x < n) : label r f th x = log (rad r (f (x + 3))) / 2 := by
  rw [label, ite_eq_left hx]

lemma label_disc' {a : ℕ} (h3 : 3 ≤ a) (ha : a < n + 3) : label r f th (a - 3) = log (rad r (f a)) / 2 := by
  rw [label_disc (by omega), show a - 3 + 3 = a by omega]

lemma ang3_third (φ : Fin 3 → ℝ) {a b : ℕ} (ha : a < 3) (hb : b < 3) (h : a ≠ b) :
    φ (third ⟨a, ha⟩ ⟨b, hb⟩) = ang3 φ (3 - a - b) := by
  have h1 : ∀ a b : Fin 3, a ≠ b → 3 - (a : ℕ) - (b : ℕ) = third a b := by decide
  have h2 : ∀ x : Fin 3, ang3 φ x = φ x := fun x => by fin_cases x <;> rfl
  rw [h1 ⟨a, ha⟩ ⟨b, hb⟩ (fun e => h (congrArg Fin.val e)), h2]

lemma f0 (S : State M f n th []) : f 0 = .inl 0 := S.side 0
lemma f1 (S : State M f n th []) : f 1 = .inl 1 := S.side 1
lemma f2 (S : State M f n th []) : f 2 = .inl 2 := S.side 2

/-- One face of a disc: its half-angle is the sum of its contributions to the equation. -/
lemma term (S : State M f n th []) (hr : ∀ i, 0 < r i) {t : ℕ × ℕ × ℕ} (ht : t ∈ th) {i : Fin n} (hv : f t.1 = .inr i)
    (hv3 : 3 ≤ t.1) : half φ r i (f t.2.1) (f t.2.2) =
      ((pairsOf n (tris th) t).map fun p => arctan (exp (p.2 * (label r f th p.1 - label r f th (t.1 - 3))))).sum
        + ((cornersOf t).map fun X => 2 * ang3 φ X).sum := by
  obtain ⟨h1, h2, h3⟩ := S.lt' (u := t.1) (v := t.2.1) (w := t.2.2) ht
  have hi : rad r (f t.1) = r i := by rw [hv]; rfl
  have hl := label_disc' (r := r) (f := f) (th := th) hv3 h1
  rw [hi] at hl
  have ble : ∀ {a : ℕ}, 3 ≤ a → Nat.ble 3 a = true := Nat.ble_eq_true_of_le
  have nble : ∀ {a : ℕ}, a < 3 → Nat.ble 3 a = false := fun h => by
    rw [Bool.eq_false_iff]; intro h'; have := Nat.le_of_ble_eq_true h'; omega
  by_cases ca : 3 ≤ t.2.1 <;> by_cases cb : 3 ≤ t.2.2
  · -- three discs
    obtain ⟨j, hj⟩ := S.disc' ca h2
    obtain ⟨k, hk⟩ := S.disc' cb h3
    obtain ⟨hm, hR⟩ := S.rotMin_spec ht hv3 ca cb
    have hlab : label r f th (n + idx (tris th) (rotMin t)) = log (faceR (r i) (r j) (r k)) / 2 := by
      rw [label, ite_eq_right (by omega), show n + idx (tris th) (rotMin t) - n = idx (tris th) (rotMin t) by omega,
        idx_spec hm]
      simp only
      rw [hR, hi, hj, hk]; rfl
    simp only [pairsOf, cornersOf, ble ca, ble cb, Bool.cond_true, Bool.true_or, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hlab, hl, Nat.cast_ofNat, hj, hk, half]
    rw [exp_two_half_sub (faceR_pos (hr i) (hr j) (hr k)) (hr i)]
    rfl
  · -- a disc and a side
    obtain ⟨j, hj⟩ := S.disc' ca h2
    have hb := S.side' (a := t.2.2) (by omega)
    have hlab := label_disc' (r := r) (f := f) (th := th) ca h2
    rw [hj] at hlab
    simp only [pairsOf, cornersOf, ble ca, nble (Nat.lt_of_not_le cb), Bool.cond_true, Bool.cond_false, Bool.true_or,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hlab, hl, Nat.cast_one, one_mul, hj, hb, half]
    rw [show rad r (.inr j) = r j from rfl, exp_half_sub (hr j) (hr i)]
  · -- a side and a disc
    obtain ⟨j, hj⟩ := S.disc' cb h3
    have hb := S.side' (a := t.2.1) (by omega)
    have hlab := label_disc' (r := r) (f := f) (th := th) cb h3
    rw [hj] at hlab
    simp only [pairsOf, cornersOf, ble cb, nble (Nat.lt_of_not_le ca), Bool.cond_true, Bool.cond_false, Bool.or_true,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hlab, hl, Nat.cast_one, one_mul, hj, hb, half]
    rw [show rad r (.inr j) = r j from rfl, exp_half_sub (hr j) (hr i)]
  · -- two sides
    have ha := S.side' (a := t.2.1) (by omega)
    have hb := S.side' (a := t.2.2) (by omega)
    have hne : t.2.1 ≠ t.2.2 := fun e => M.ne (M.adj (M.cyc (S.face (u := t.1) (v := t.2.1) (w := t.2.2) ht))) (by rw [e])
    simp only [pairsOf, cornersOf, nble (Nat.lt_of_not_le ca), nble (Nat.lt_of_not_le cb), Bool.cond_false,
      Bool.or_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ha, hb, half]
    exact congrArg (2 * ·) (ang3_third φ (Nat.lt_of_not_le ca) (Nat.lt_of_not_le cb) hne)

/-- Consecutive discs along side `2`. -/
lemma chain_spec (S : State M f n th []) (hr : ∀ i, 0 < r i) : ∀ (l : List ℕ) (a : ℕ) (i : Fin n), f (a + 3) = .inr i →
    a < n → chainFrom th (a + 3) l = true →
    (1 - exp (2 * label r f th ((a :: l).getLast (by simp)))) * tan (2 * φ 0) - M.pos 2 i
      = 2 * links (label r f th) a l
  | [], a, i, hi, ha, h => by
    have hF := S.face (find_eq_succ (w := 1) (beq_iff.1 h))
    rw [S.f2, hi, S.f1] at hF
    have := M.last (s := 2) hF
    have hl := label_disc (r := r) (f := f) (th := th) ha
    rw [hi] at hl
    simp only [List.getLast_singleton, links, hl]
    rw [show (2 : ℝ) * (log (rad r (.inr i)) / 2) = log (r i) by simp only [rad]; ring, exp_log (hr i), this]
    simp
  | b :: l, a, i, hi, ha, h => by
    simp only [chainFrom, Bool.and_eq_true] at h
    have hmem := find_eq_succ (w := b + 3) (beq_iff.1 h.1)
    have hF := S.face hmem
    have hb : b < n := by have := (S.lt' hmem).2.2; omega
    obtain ⟨j, hj⟩ := S.disc b hb
    rw [S.f2, hi, hj] at hF
    have h1 := M.step (s := 2) hF
    have h2 := chain_spec S hr l b j hj hb h.2
    have hla := label_disc (r := r) (f := f) (th := th) ha
    have hlb := label_disc (r := r) (f := f) (th := th) hb
    rw [hi] at hla
    rw [hj] at hlb
    have e : exp (label r f th a + label r f th b) = √(r i * r j) := by
      rw [hla, hlb, ← add_div]
      simp only [rad]
      rw [← log_mul (hr i).ne' (hr j).ne', exp_half, exp_log (mul_pos (hr i) (hr j))]
    simp only [links, e]
    rw [List.getLast_cons (by simp)]
    linarith

/-- **The labels of the model solve the equations of the compiled graph.** -/
theorem solves (S : State M f n th []) (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i ≤ 1) {G : Graph}
    (hG : G.nodes = compile n th) (hch : chainFrom th 0 G.chain = true) : G.Solves n φ (label r f th) where
  le x hx := by
    obtain ⟨i, hi⟩ := S.disc x hx
    rw [label_disc hx, hi]
    have := log_nonpos (hr i).le (hr1 i)
    simp only [rad]; linarith
  node nd hnd := by
    rw [hG, compile, List.mem_append] at hnd
    rcases hnd with hnd | hnd
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hnd
      have hx := List.mem_range.1 hx
      obtain ⟨i, hi⟩ := S.disc x hx
      rw [← S.sum_faces hi (by omega)]
      simp only [angleSum]
      have hall : ∀ t ∈ facesAt th (x + 3), t ∈ th ∧ t.1 = x + 3 := by
        intro t ht; simpa only [facesAt, List.mem_filter, beq_iff] using ht
      generalize facesAt th (x + 3) = L at hall
      induction L with
      | nil => simp
      | cons t L ih =>
        have h1 := hall t List.mem_cons_self
        have h2 := ih fun t ht => hall t (List.mem_cons_of_mem _ ht)
        have h3 := S.term hr h1.1 (i := i) (by rw [h1.2, hi]) (by omega)
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        rw [h3, ← h2, show t.1 - 3 = x by omega]
        ring
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hnd
      have hm := List.mem_range.1 hm
      obtain ⟨t, ht, e⟩ : ∃ t, t ∈ tris th ∧ (tris th).getD m (0, 0, 0) = t :=
        ⟨_, List.getElem_mem hm, by simp [List.getD, hm]⟩
      obtain ⟨ht, h3, h4, h5⟩ := mem_tris.1 ht
      obtain ⟨l1, l2, l3⟩ := S.lt' (u := t.1) (v := t.2.1) (w := t.2.2) ht
      have p1 := rad_pos hr (f t.1)
      have p2 := rad_pos hr (f t.2.1)
      have p3 := rad_pos hr (f t.2.2)
      have hlab : label r f th (n + m) = log (faceR (rad r (f t.1)) (rad r (f t.2.1)) (rad r (f t.2.2))) / 2 := by
        rw [label, ite_eq_right (by omega), show n + m - n = m by omega, e]
      have hR := faceR_pos p1 p2 p3
      simp only [e, angleSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hlab,
        label_disc' (r := r) (f := f) (th := th) h3 l1, label_disc' (r := r) (f := f) (th := th) (by omega : 3 ≤ t.2.1) l2,
        label_disc' (r := r) (f := f) (th := th) (by omega : 3 ≤ t.2.2) l3, Nat.cast_ofNat]
      rw [exp_two_half_sub p1 hR, exp_two_half_sub p2 hR, exp_two_half_sub p3 hR, ← add_assoc]
      exact arctan_faceR p1 p2 p3
  length a l h := by
    rw [h] at hch
    simp only [chainFrom, Bool.and_eq_true] at hch
    have hmem := find_eq_succ (w := a + 3) (beq_iff.1 hch.1)
    have hF := S.face hmem
    have ha : a < n := by have := (S.lt' hmem).2.2; omega
    obtain ⟨i, hi⟩ := S.disc a ha
    rw [S.f2, S.f0, hi] at hF
    have h1 := M.first (s := 2) hF
    have h2 := S.chain_spec hr l a i hi ha hch.2
    have hla := label_disc (r := r) (f := f) (th := th) ha
    rw [hi] at hla
    rw [show (2 : ℝ) * label r f th a = log (r i) by rw [hla]; simp only [rad]; ring, exp_log (hr i)]
    have h1 : M.pos 2 i = -((1 - r i) * tan (2 * φ 1)) := h1
    linarith

end Search.State

end Malfatti
