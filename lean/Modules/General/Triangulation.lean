import Modules.General.FrameExists
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The faces of an optimal packing

`Triangulation P` collects what later files use about the contact graph of an optimal packing `P`: a set of faces
`Face u v w` (three nodes touching each other, listed anticlockwise) such that every contact has a face on both sides,
and the angles of the faces around each disc add up to `2 π`. `exists_triangulation` builds it from the contact
drawing: `Face u v w` says that `w` is the next node after `v` anticlockwise around `u`.
-/

namespace Malfatti

open Triangle Variational Real

namespace Packing

variable {T : Triangle} {n : ℕ} {P : Packing T n}

variable (P) in
/-- The angle at the centre of disc `i` between the directions of the nodes `v` and `w`. -/
noncomputable def ang (i : Fin n) (v w : Node n) : ℝ :=
  arccos (dot (P.dirVec i v) (P.dirVec i w) / (P.dirLen i v * P.dirLen i w))

variable (P) in
/-- The faces of the contact graph of an optimal packing, with orientation. -/
structure Triangulation where
  /-- `Face u v w`: the nodes `u`, `v`, `w` touch each other and bound a face, anticlockwise. -/
  Face : Node n → Node n → Node n → Prop
  cyc : ∀ {u v w}, Face u v w → Face v w u
  unique : ∀ {u v w w'}, Face u v w → Face u v w' → w = w'
  adj : ∀ {u v w}, Face u v w → P.Adj u v
  next : ∀ {i v}, P.Adj (.inr i) v → ∃ w, Face (.inr i) v w
  prev : ∀ {i v}, P.Adj (.inr i) v → ∃ w, Face (.inr i) w v
  side : ∀ s, ∃ w, Face (.inl s) (.inl (s + 1)) w
  outer : ∀ s w, ¬ Face (.inl (s + 1)) (.inl s) w
  /-- The turn from `v` to `w` around disc `i` is anticlockwise by less than a half turn. -/
  turn : ∀ {i v w}, Face (.inr i) v w → 0 < cross (P.dirVec i v) (P.dirVec i w)
  /-- **Angle sum**: a non-empty set of faces around a disc that is closed under passing to the next face fills
  the full angle. -/
  angles : ∀ (i : Fin n) (S : Finset (Node n × Node n)), S.Nonempty → (∀ p ∈ S, Face (.inr i) p.1 p.2) →
    (∀ p ∈ S, ∃ q ∈ S, q.1 = p.2) → ∑ p ∈ S, P.ang i p.1 p.2 = 2 * π
  /-- **Connectedness**: walking through faces and across contacts, starting at the sides, one reaches every disc. -/
  connected : ∀ D : Node n → Node n → Prop, (∀ {u v}, D u v → P.Adj u v) → (∀ s, D (.inl s) (.inl (s + 1))) →
    (∀ {u v w}, D u v → Face u v w → D v w ∧ D w u) →
    (∀ {u v}, D u v → (∀ s, ¬ (u = .inl s ∧ v = .inl (s + 1))) → D v u) → ∀ i, ∃ v, D v (.inr i)
  /-- **Euler's bound**: at most `3 n + 3` contacts, each counted in both directions. -/
  card_le : ∀ S : Finset (Node n × Node n), (∀ p ∈ S, P.Adj p.1 p.2) → S.card ≤ 6 * n + 6

namespace Frame

variable (F : Frame P)

/-- Direction of the node `q` seen from disc `i`, as an angle in `(-π/2, 3π/2)`. -/
noncomputable def dir (i : Fin n) (q : Node n) : ℝ :=
  if 0 < dot F.d (P.dirVec i q) then arctan (F.slope i q) else arctan (F.slope i q) + π

/-- Polar coordinates of `dirVec` in the turned plane. -/
lemma polar {i : Fin n} {q : Node n} (ha : P.Adj (.inr i) q) :
    dot F.d (P.dirVec i q) = √(F.d.1 ^ 2 + F.d.2 ^ 2) * P.dirLen i q * cos (F.dir i q) ∧
    cross F.d (P.dirVec i q) = √(F.d.1 ^ 2 + F.d.2 ^ 2) * P.dirLen i q * sin (F.dir i q) := by
  have hX := F.dirVec_ne i ha.ne.symm
  have hl := dirLen_pos F.r_pos i q
  have hsq := dirVec_sq ha
  set X := dot F.d (P.dirVec i q) with hXdef
  set Y := cross F.d (P.dirVec i q) with hYdef
  set R := √(F.d.1 ^ 2 + F.d.2 ^ 2) with hR
  have hRpos : 0 < R := Real.sqrt_pos.2 F.d_sq
  have hR2 : R ^ 2 = F.d.1 ^ 2 + F.d.2 ^ 2 := Real.sq_sqrt F.d_sq.le
  have hm : F.slope i q = Y / X := rfl
  have hXY : X ^ 2 + Y ^ 2 = (R * P.dirLen i q) ^ 2 := by
    rw [mul_pow, hR2, ← hsq, hXdef, hYdef]; simp only [dot, cross]; ring
  -- `√(1 + m²) |X| = R |D|`
  have hs : √(1 + (Y / X) ^ 2) * |X| = R * P.dirLen i q := by
    have h1 : (√(1 + (Y / X) ^ 2) * |X|) ^ 2 = (R * P.dirLen i q) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs, ← hXY]; field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have hs0 : 0 < √(1 + (Y / X) ^ 2) := Real.sqrt_pos.2 (by positivity)
  unfold dir
  rw [← hXdef, hm]
  split
  · next h =>
    rw [abs_of_pos h] at hs
    rw [cos_arctan, sin_arctan, ← hs]
    constructor <;> field_simp
  · next h =>
    have h : X < 0 := lt_of_le_of_ne (not_lt.1 h) hX
    rw [abs_of_neg h] at hs
    rw [cos_add_pi, sin_add_pi, cos_arctan, sin_arctan, ← hs]
    constructor <;> field_simp

/-- Inner and cross product of two directions, through the difference of the angles. -/
lemma dot_cross_dir {i : Fin n} {q q' : Node n} (ha : P.Adj (.inr i) q) (ha' : P.Adj (.inr i) q') :
    dot (P.dirVec i q) (P.dirVec i q') = P.dirLen i q * P.dirLen i q' * cos (F.dir i q' - F.dir i q) ∧
    cross (P.dirVec i q) (P.dirVec i q') = P.dirLen i q * P.dirLen i q' * sin (F.dir i q' - F.dir i q) := by
  obtain ⟨a1, a2⟩ := F.polar ha
  obtain ⟨b1, b2⟩ := F.polar ha'
  have hR2 : √(F.d.1 ^ 2 + F.d.2 ^ 2) ^ 2 = F.d.1 ^ 2 + F.d.2 ^ 2 := Real.sq_sqrt F.d_sq.le
  have hd := F.d_sq.ne'
  constructor
  · apply mul_left_cancel₀ hd
    have : (F.d.1 ^ 2 + F.d.2 ^ 2) * dot (P.dirVec i q) (P.dirVec i q')
        = dot F.d (P.dirVec i q) * dot F.d (P.dirVec i q') + cross F.d (P.dirVec i q) * cross F.d (P.dirVec i q') := by
      simp only [dot, cross]; ring
    rw [this, a1, a2, b1, b2, cos_sub]
    linear_combination (P.dirLen i q * P.dirLen i q' * (cos (F.dir i q') * cos (F.dir i q)
      + sin (F.dir i q') * sin (F.dir i q))) * hR2
  · apply mul_left_cancel₀ hd
    have : (F.d.1 ^ 2 + F.d.2 ^ 2) * cross (P.dirVec i q) (P.dirVec i q')
        = dot F.d (P.dirVec i q) * cross F.d (P.dirVec i q') - cross F.d (P.dirVec i q) * dot F.d (P.dirVec i q') := by
      simp only [dot, cross]; ring
    rw [this, a1, a2, b1, b2, sin_sub]
    linear_combination (P.dirLen i q * P.dirLen i q' * (sin (F.dir i q') * cos (F.dir i q)
      - cos (F.dir i q') * sin (F.dir i q))) * hR2

/-- If the directions of `v` and `w` differ by a gap in `(0, π)`, up to a full turn, the angle is the gap. -/
lemma ang_eq {i : Fin n} {v w : Node n} (hv : P.Adj (.inr i) v) (hw : P.Adj (.inr i) w) {k : ℕ} {g : ℝ}
    (hg : g = F.dir i w - F.dir i v + k * (2 * π)) (h0 : 0 < g) (h1 : g < π) :
    P.ang i v w = g ∧ 0 < cross (P.dirVec i v) (P.dirVec i w) := by
  obtain ⟨a, b⟩ := F.dot_cross_dir hv hw
  have hl := dirLen_pos F.r_pos i v
  have hl' := dirLen_pos F.r_pos i w
  have hc : cos (F.dir i w - F.dir i v) = cos g := by rw [hg, cos_add_nat_mul_two_pi]
  have hs : sin (F.dir i w - F.dir i v) = sin g := by rw [hg, sin_add_nat_mul_two_pi]
  constructor
  · rw [ang, a, hc, mul_div_cancel_left₀ _ (by positivity), arccos_cos h0.le h1.le]
  · rw [b, hs]
    have := sin_pos_of_pos_of_lt_pi h0 h1
    positivity

/-! ### Edges at a disc -/

/-- The edges of the drawing at a node `u` go to its neighbours. -/
lemma other_spec {u : Node n} {e : F.Edge} (h : F.drawing.l e = u ∨ F.drawing.r e = u) :
    P.Adj u (F.drawing.other u e) ∧
    ((F.nx u < F.nx (F.drawing.other u e) ∧ e.1 = (u, F.drawing.other u e)) ∨
     (F.nx (F.drawing.other u e) < F.nx u ∧ e.1 = (F.drawing.other u e, u))) := by
  obtain ⟨⟨a, b⟩, hlt, hadj⟩ := e
  simp only [drawing, Drawing.other] at h hlt hadj ⊢
  by_cases hc : a = u
  · subst hc; simp only [ite_true]; exact ⟨hadj, Or.inl ⟨hlt, trivial⟩⟩
  · obtain rfl := h.resolve_left hc
    simp only [hc, ite_false]; exact ⟨hadj.symm, Or.inr ⟨hlt, trivial⟩⟩

/-- An edge at `u` is determined by its other end. -/
lemma other_inj {u : Node n} {e f : F.Edge} (he : F.drawing.l e = u ∨ F.drawing.r e = u)
    (hf : F.drawing.l f = u ∨ F.drawing.r f = u) (h : F.drawing.other u e = F.drawing.other u f) : e = f := by
  obtain ⟨-, h1⟩ := F.other_spec he
  obtain ⟨-, h2⟩ := F.other_spec hf
  rw [← h] at h2
  apply Subtype.ext
  rcases h1 with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases h2 with ⟨h2, e2⟩ | ⟨h2, e2⟩
  · rw [e1, e2]
  · exact absurd h1 h2.asymm
  · exact absurd h1 h2.asymm
  · rw [e1, e2]

/-- Every contact of `u` is an edge at `u`. -/
lemma exists_edge {u v : Node n} (h : P.Adj u v) :
    ∃ e : F.Edge, (F.drawing.l e = u ∨ F.drawing.r e = u) ∧ F.drawing.other u e = v := by
  by_cases hlt : F.nx u < F.nx v
  · exact ⟨⟨(u, v), hlt, h⟩, Or.inl rfl, by simp [Drawing.other, drawing]⟩
  · have hlt : F.nx v < F.nx u := lt_of_le_of_ne (not_lt.1 hlt) fun e => h.ne (F.nx_injective e).symm
    exact ⟨⟨(v, u), hlt, h.symm⟩, Or.inr rfl, by simp [Drawing.other, drawing, h.ne.symm]⟩

lemma next_ends {u : Node n} {e f : F.Edge} (h : F.drawing.Next u e f) :
    (F.drawing.l e = u ∨ F.drawing.r e = u) ∧ (F.drawing.l f = u ∨ F.drawing.r f = u) := by
  cases h with
  | rr hc hl => exact ⟨Or.inl (hc.1.trans hl), Or.inl hl⟩
  | ll hc hr => exact ⟨Or.inr hr, Or.inr (Eq.trans hc.1 hr)⟩
  | up h1 _ h3 => exact ⟨Or.inl h1, Or.inr h3⟩
  | down h1 _ h3 => exact ⟨Or.inr h1, Or.inl h3⟩

/-- Height of an edge at disc `i`. -/
lemma hgt_other {i : Fin n} {e : F.Edge} (h : F.drawing.l e = .inr i ∨ F.drawing.r e = .inr i) (s : ℝ) :
    F.drawing.h e s = F.line i (F.drawing.other (.inr i) e) s := by
  obtain ⟨ha, h1⟩ := F.other_spec h
  show F.hgt e.1.1 e.1.2 s = _
  set q := F.drawing.other (.inr i) e
  rcases h1 with ⟨-, e1⟩ | ⟨-, e1⟩
  · rw [e1]; rfl
  · rw [e1]
    rcases q with k | j
    · rfl
    · exact F.line_symm ha.1.symm s

/-- Two edges leaving disc `i` on the same side compare like their slopes (to the right), or oppositely (to the left). -/
lemma lt_iff_slope {i : Fin n} {e f : F.Edge} (he : F.drawing.l e = .inr i ∨ F.drawing.r e = .inr i)
    (hf : F.drawing.l f = .inr i ∨ F.drawing.r f = .inr i) :
    (F.drawing.l e = .inr i → F.drawing.l f = .inr i →
      (F.drawing.Lt e f ↔ F.slope i (F.drawing.other (.inr i) e) < F.slope i (F.drawing.other (.inr i) f))) ∧
    (F.drawing.r e = .inr i → F.drawing.r f = .inr i →
      (F.drawing.Lt e f ↔ F.slope i (F.drawing.other (.inr i) f) < F.slope i (F.drawing.other (.inr i) e))) := by
  have key : ∀ s, F.drawing.h e s < F.drawing.h f s ↔
      F.slope i (F.drawing.other (.inr i) e) * (s - F.nx (.inr i))
        < F.slope i (F.drawing.other (.inr i) f) * (s - F.nx (.inr i)) := by
    intro s; rw [F.hgt_other he, F.hgt_other hf]; simp only [line, nx]
    constructor <;> intro h <;> linarith
  constructor
  · intro h1 h2
    constructor
    · rintro ⟨s, s1, -, -, -, hs⟩
      rw [h1] at s1
      exact lt_of_mul_lt_mul_right ((key s).1 hs) (sub_pos.2 s1).le
    · intro h
      obtain ⟨s, s1, s2⟩ := F.drawing.exists_common (.inr i)
      exact ⟨s, h1 ▸ s1, s2 e h1, h2 ▸ s1, s2 f h2, (key s).2 (mul_lt_mul_of_pos_right h (sub_pos.2 s1))⟩
  · intro h1 h2
    constructor
    · rintro ⟨s, -, s1, -, -, hs⟩
      rw [h1] at s1
      have := (key s).1 hs
      have h3 : s - F.nx (.inr i) < 0 := sub_neg.2 s1
      nlinarith
    · intro h
      obtain ⟨s, s1, s2⟩ := F.drawing.flipX.exists_common (.inr i)
      have s1 : -s < F.nx (.inr i) := by have : -F.nx (.inr i) < s := s1; linarith
      have s2 : ∀ g, F.drawing.r g = .inr i → F.drawing.x (F.drawing.l g) < -s := fun g hg => by
        have : s < -F.drawing.x (F.drawing.l g) := s2 g hg
        linarith
      exact ⟨-s, s2 e h1, h1 ▸ s1, s2 f h2, h2 ▸ s1, (key _).2 (mul_lt_mul_of_neg_right h (sub_neg.2 s1))⟩

lemma dir_right {i : Fin n} {e : F.Edge} (h : F.drawing.l e = .inr i) :
    F.dir i (F.drawing.other (.inr i) e) = arctan (F.slope i (F.drawing.other (.inr i) e)) := by
  obtain ⟨-, h1⟩ := F.other_spec (Or.inl h)
  have h2 : F.nx (.inr i) < F.nx (F.drawing.other (.inr i) e) := by
    rcases h1 with ⟨h1, -⟩ | ⟨h1, e1⟩
    · exact h1
    · have : F.drawing.other (.inr i) e = .inr i := (congrArg Prod.fst e1).symm.trans h
      rw [this] at h1; exact absurd h1 (lt_irrefl _)
  rw [dir, ite_eq_left ((F.nx_lt_iff i _).1 h2)]

lemma dir_left {i : Fin n} {e : F.Edge} (h : F.drawing.r e = .inr i) :
    F.dir i (F.drawing.other (.inr i) e) = arctan (F.slope i (F.drawing.other (.inr i) e)) + π := by
  obtain ⟨-, h1⟩ := F.other_spec (Or.inr h)
  have h2 : F.nx (F.drawing.other (.inr i) e) < F.nx (.inr i) := by
    rcases h1 with ⟨h1, e1⟩ | ⟨h1, -⟩
    · have : F.drawing.other (.inr i) e = .inr i := (congrArg Prod.snd e1).symm.trans h
      rw [this] at h1; exact absurd h1 (lt_irrefl _)
    · exact h1
  rw [dir, ite_eq_right fun h3 => h2.asymm ((F.nx_lt_iff i _).2 h3)]

/-- **Locking bounds the turn over the top.** If the steepest edge to the right of disc `i` were not steeper than
the flattest edge to its left, all contacts would lie in a half-plane. -/
lemma slope_lt_top (hP : P.Optimal) {i : Fin n} {e f : F.Edge} (he : F.drawing.l e = .inr i)
    (hemax : ∀ g, F.drawing.l g = .inr i → ¬ F.drawing.Lt e g) (hf : F.drawing.r f = .inr i)
    (hfmax : ∀ g, F.drawing.r g = .inr i → ¬ F.drawing.Lt f g) :
    F.slope i (F.drawing.other (.inr i) f) < F.slope i (F.drawing.other (.inr i) e) := by
  by_contra hc
  push Not at hc
  set m := F.slope i (F.drawing.other (.inr i) e)
  -- the direction orthogonal to the line of slope `m`
  let v : ℝ × ℝ := (-F.d.2 - m * F.d.1, F.d.1 - m * F.d.2)
  have hv : ∀ w : ℝ × ℝ, dot w v = cross F.d w - m * dot F.d w := fun w => by
    simp only [dot, cross, v]; ring
  have hv0 : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
    have : v.1 ^ 2 + v.2 ^ 2 = (1 + m ^ 2) * (F.d.1 ^ 2 + F.d.2 ^ 2) := by simp only [v]; ring
    rw [this]; have := F.d_sq; positivity
  -- every contact lies weakly below
  have key : ∀ q, P.Adj (.inr i) q → dot (P.dirVec i q) v ≤ 0 := by
    intro q hq
    have hX := F.dirVec_ne i hq.ne.symm
    obtain ⟨g, hg, rfl⟩ := F.exists_edge hq
    have hs : cross F.d (P.dirVec i (F.drawing.other (.inr i) g))
        = F.slope i (F.drawing.other (.inr i) g) * dot F.d (P.dirVec i (F.drawing.other (.inr i) g)) := by
      rw [slope, div_mul_cancel₀ _ hX]
    rw [hv, hs, ← sub_mul]
    obtain ⟨-, h1⟩ := F.other_spec hg
    rcases h1 with ⟨h1, e1⟩ | ⟨h1, e1⟩
    · have hl : F.drawing.l g = .inr i := congrArg Prod.fst e1
      have h2 := (F.lt_iff_slope (Or.inl he) hg).1 he hl |>.not.1 (hemax g hl)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ((F.nx_lt_iff i _).1 h1).le
    · have hr : F.drawing.r g = .inr i := congrArg Prod.snd e1
      have h2 := (F.lt_iff_slope (Or.inr hf) hg).2 hf hr |>.not.1 (hfmax g hr)
      refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
      exact not_lt.1 fun h3 => h1.asymm ((F.nx_lt_iff i _).2 h3)
  rcases hP.locked_dir i v hv0 with ⟨k, hk, hpos⟩ | ⟨j, hj, hk, hpos⟩
  · exact absurd hpos (not_lt.2 (key (.inl k) hk))
  · exact absurd hpos (not_lt.2 (key (.inr j) ⟨hj.symm, hk⟩))

/-- The same from below. -/
lemma slope_lt_bot (hP : P.Optimal) {i : Fin n} {e f : F.Edge} (he : F.drawing.r e = .inr i)
    (hemin : ∀ g, F.drawing.r g = .inr i → ¬ F.drawing.Lt g e) (hf : F.drawing.l f = .inr i)
    (hfmin : ∀ g, F.drawing.l g = .inr i → ¬ F.drawing.Lt g f) :
    F.slope i (F.drawing.other (.inr i) f) < F.slope i (F.drawing.other (.inr i) e) := by
  by_contra hc
  push Not at hc
  set m := F.slope i (F.drawing.other (.inr i) f)
  let v : ℝ × ℝ := (F.d.2 + m * F.d.1, -F.d.1 + m * F.d.2)
  have hv : ∀ w : ℝ × ℝ, dot w v = m * dot F.d w - cross F.d w := fun w => by
    simp only [dot, cross, v]; ring
  have hv0 : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
    have : v.1 ^ 2 + v.2 ^ 2 = (1 + m ^ 2) * (F.d.1 ^ 2 + F.d.2 ^ 2) := by simp only [v]; ring
    rw [this]; have := F.d_sq; positivity
  have key : ∀ q, P.Adj (.inr i) q → dot (P.dirVec i q) v ≤ 0 := by
    intro q hq
    have hX := F.dirVec_ne i hq.ne.symm
    obtain ⟨g, hg, rfl⟩ := F.exists_edge hq
    have hs : cross F.d (P.dirVec i (F.drawing.other (.inr i) g))
        = F.slope i (F.drawing.other (.inr i) g) * dot F.d (P.dirVec i (F.drawing.other (.inr i) g)) := by
      rw [slope, div_mul_cancel₀ _ hX]
    rw [hv, hs, ← sub_mul]
    obtain ⟨-, h1⟩ := F.other_spec hg
    rcases h1 with ⟨h1, e1⟩ | ⟨h1, e1⟩
    · have hl : F.drawing.l g = .inr i := congrArg Prod.fst e1
      have h2 := (F.lt_iff_slope hg (Or.inl hf)).1 hl hf |>.not.1 (hfmin g hl)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ((F.nx_lt_iff i _).1 h1).le
    · have hr : F.drawing.r g = .inr i := congrArg Prod.snd e1
      have h2 := (F.lt_iff_slope hg (Or.inr he)).2 hr he |>.not.1 (hemin g hr)
      refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
      exact not_lt.1 fun h3 => h1.asymm ((F.nx_lt_iff i _).2 h3)
  rcases hP.locked_dir i v hv0 with ⟨k, hk, hpos⟩ | ⟨j, hj, hk, hpos⟩
  · exact absurd hpos (not_lt.2 (key (.inl k) hk))
  · exact absurd hpos (not_lt.2 (key (.inr j) ⟨hj.symm, hk⟩))

/-! ### The face relation -/

/-- `w` is the next node after `v`, anticlockwise around `u`. -/
def Face (u v w : Node n) : Prop :=
  ∃ e f : F.Edge, F.drawing.Next u e f ∧ F.drawing.other u e = v ∧ F.drawing.other u f = w

/-- **The gap between consecutive directions** around a disc is in `(0, π)`; exactly at the step from the lowest edge
on the left to the lowest edge on the right a full turn is added. -/
lemma next_gap (hP : P.Optimal) {i : Fin n} {e f : F.Edge} (h : F.drawing.Next (.inr i) e f) :
    ∃ k : ℕ, k = (if F.drawing.r e = .inr i ∧ F.drawing.l f = .inr i then 1 else 0) ∧
      0 < F.dir i (F.drawing.other (.inr i) f) - F.dir i (F.drawing.other (.inr i) e) + k * (2 * π) ∧
      F.dir i (F.drawing.other (.inr i) f) - F.dir i (F.drawing.other (.inr i) e) + k * (2 * π) < π := by
  obtain ⟨he, hf⟩ := F.next_ends h
  have bnd := fun x => And.intro (neg_pi_div_two_lt_arctan x) (arctan_lt_pi_div_two x)
  have be := bnd (F.slope i (F.drawing.other (.inr i) e))
  have bf := bnd (F.slope i (F.drawing.other (.inr i) f))
  have no : ∀ g : F.Edge, ¬ (F.drawing.l g = .inr i ∧ F.drawing.r g = .inr i) := fun g hg => by
    have := F.drawing.x_lt g; rw [hg.1, hg.2] at this; exact lt_irrefl _ this
  refine ⟨_, rfl, ?_⟩
  cases h with
  | rr hc hl =>
    have hl' : F.drawing.l e = .inr i := hc.1.trans hl
    have hs := (F.lt_iff_slope he hf).1 hl' hl |>.1 hc.2.1
    have hm := arctan_strictMono hs
    rw [ite_eq_right fun h => no e ⟨hl', h.1⟩, F.dir_right hl, F.dir_right hl']
    constructor <;> push_cast <;> linarith [be.1, be.2, bf.1, bf.2]
  | ll hc hr =>
    have hr' : F.drawing.r f = .inr i := Eq.trans hc.1 hr
    have hs := (F.lt_iff_slope hf he).2 hr' hr |>.1 (Drawing.flipX_lt.1 hc.2.1)
    have hm := arctan_strictMono hs
    rw [ite_eq_right fun h => no f ⟨h.2, hr'⟩, F.dir_left hr, F.dir_left hr']
    constructor <;> push_cast <;> linarith [be.1, be.2, bf.1, bf.2]
  | up h1 h2 h3 h4 =>
    have hm := arctan_strictMono (F.slope_lt_top hP h1 h2 h3 h4)
    rw [ite_eq_right fun h => no e ⟨h1, h.1⟩, F.dir_right h1, F.dir_left h3]
    constructor <;> push_cast <;> linarith [be.1, be.2, bf.1, bf.2]
  | down h1 h2 h3 h4 =>
    have hm := arctan_strictMono (F.slope_lt_bot hP h1 h2 h3 h4)
    rw [ite_eq_left ⟨h1, h3⟩, F.dir_left h1, F.dir_right h3]
    constructor <;> push_cast <;> linarith [be.1, be.2, bf.1, bf.2]

/-- The roof passes above, and the floor below, every disc. -/
lemma sees_disc (i : Fin n) (c : Bool) : F.drawing.Sees (.inr i, c) := by
  have hi := F.ctr_lt i
  have hb := F.ctr_bound i
  have hM := F.M_pos
  cases c
  · have hlt : F.nx (.inl F.b) < F.nx (.inl (F.b + 1)) := by rw [nx_b, nx_b1]; linarith
    refine ⟨⟨(.inl F.b, .inl (F.b + 1)), hlt, F.b_ne_b1⟩, ?_, ?_, ?_⟩
    · show F.nx (.inl F.b) < _; rw [nx_b]; exact hi.1
    · show _ < F.nx (.inl (F.b + 1)); rw [nx_b1]; exact hi.2
    · change F.hgt (.inl F.b) (.inl (F.b + 1)) (F.nx (.inr i)) < F.ny (.inr i)
      simpa [hgt, F.b1_ne_b2] using hb.1
  · have hlt : F.nx (.inl F.b) < F.nx (.inl (F.b + 2)) := by rw [nx_b, nx_b2]; linarith
    refine ⟨⟨(.inl F.b, .inl (F.b + 2)), hlt, F.b_ne_b2⟩, ?_, ?_, ?_⟩
    · show F.nx (.inl F.b) < _; rw [nx_b]; exact hi.1
    · change dot F.d (P.ctr i) < F.nx (.inl (F.b + 2)); rw [nx_b2]; linarith [hi.2]
    · change F.ny (.inr i) < F.hgt (.inl F.b) (.inl (F.b + 2)) (F.nx (.inr i))
      simpa [hgt] using hb.2

end Frame

end Packing

/-! ### Extremal edges at a vertex -/

namespace Drawing

variable {V E : Type*} [Fintype E] {D : Drawing V E}

/-- Among the edges leaving `v` to the right there is a topmost one. -/
lemma exists_top {v : V} (h : ∃ e, D.l e = v) : ∃ e, D.l e = v ∧ ∀ g, D.l g = v → ¬ D.Lt e g := by
  classical
  obtain ⟨s, hs, hs'⟩ := D.exists_common v
  obtain ⟨e₀, he₀⟩ := h
  obtain ⟨e, he, hmax⟩ := (Finset.univ.filter fun e => D.l e = v).exists_max_image
    (fun e => D.h e s) ⟨e₀, by simp [he₀]⟩
  have he : D.l e = v := by simpa using he
  refine ⟨e, he, fun g hg hlt => ?_⟩
  exact absurd (hmax g (by simp [hg])) (not_le.2 (hlt.all (he ▸ hs) (hs' _ he) (hg ▸ hs) (hs' _ hg)))

lemma exists_bot {v : V} (h : ∃ e, D.l e = v) : ∃ e, D.l e = v ∧ ∀ g, D.l g = v → ¬ D.Lt g e := by
  obtain ⟨e, he, h'⟩ := exists_top (D := D.flipY) h
  exact ⟨e, he, fun g hg hlt => h' g hg (flipY_lt.2 hlt)⟩

lemma exists_top_r {v : V} (h : ∃ e, D.r e = v) : ∃ e, D.r e = v ∧ ∀ g, D.r g = v → ¬ D.Lt e g := by
  obtain ⟨e, he, h'⟩ := exists_top (D := D.flipX) h
  exact ⟨e, he, fun g hg hlt => h' g hg (flipX_lt.2 hlt)⟩

lemma exists_bot_r {v : V} (h : ∃ e, D.r e = v) : ∃ e, D.r e = v ∧ ∀ g, D.r g = v → ¬ D.Lt g e := by
  obtain ⟨e, he, h'⟩ := exists_bot (D := D.flipX) h
  exact ⟨e, he, fun g hg hlt => h' g hg (flipX_lt.2 hlt)⟩

/-- Around a vertex with edges on both sides that sees something above and below, every edge has a successor. -/
lemma exists_next {u : V} (hl : ∃ e, D.l e = u) (hr : ∃ e, D.r e = u) (hs : ∀ c, D.Sees (u, c)) {e : E}
    (he : D.l e = u ∨ D.r e = u) : ∃ f, D.Next u e f := by
  rcases he with he | he
  · by_cases h : ∃ g, D.l g = u ∧ D.Lt e g
    · obtain ⟨g, hg, hlt⟩ := h
      obtain ⟨f, hf⟩ := exists_corner_above (hg.trans he.symm) hlt
      exact ⟨f, .rr hf (hf.1.symm.trans he)⟩
    · push Not at h
      obtain ⟨f, hf, hf'⟩ := exists_top_r hr
      exact ⟨f, .up he h hf hf' (hs true)⟩
  · by_cases h : ∃ g, D.r g = u ∧ D.Lt g e
    · obtain ⟨g, hg, hlt⟩ := h
      obtain ⟨f, hf⟩ := exists_corner (D := D.flipX) (hg.trans he.symm) (flipX_lt.2 hlt)
      exact ⟨f, .ll hf he⟩
    · push Not at h
      obtain ⟨f, hf, hf'⟩ := exists_bot hl
      exact ⟨f, .down he h hf hf' (hs false)⟩

/-- In the same situation every edge has a predecessor. -/
lemma exists_prev {u : V} (hl : ∃ e, D.l e = u) (hr : ∃ e, D.r e = u) (hs : ∀ c, D.Sees (u, c)) {f : E}
    (hf : D.l f = u ∨ D.r f = u) : ∃ e, D.Next u e f := by
  obtain ⟨e, he⟩ := exists_next (D := D.flipY) (u := u) hl hr (fun c => by
    have := hs (!c)
    cases c <;> simpa [Sees, flipY_over, flipY_under] using this) hf
  exact ⟨e, he.of_flipY⟩

end Drawing

namespace Packing

variable {T : Triangle} {n : ℕ} {P : Packing T n}

namespace Frame

variable (F : Frame P)

open Classical in
lemma Face.cyc (hP : P.Optimal) {u v w : Node n} (h : F.Face u v w) : F.Face v w u := by
  obtain ⟨e, f, hn, rfl, rfl⟩ := h
  obtain ⟨g, h1, -, h3⟩ := (F.full hP).next_closes hn
  obtain ⟨he, hf⟩ := F.next_ends hn
  have e1 : F.drawing.other (F.drawing.other u e) g = F.drawing.other u f := by
    have hx := F.drawing.x_lt g
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp [Drawing.other, h3, h4]
    · have : F.drawing.l g ≠ F.drawing.other u e := fun h => by
        rw [h, h4] at hx; exact lt_irrefl _ hx
      conv_lhs => rw [Drawing.other]
      rw [ite_eq_right this, h3]
  have e2 : F.drawing.other (F.drawing.other u e) e = u := by
    have hx := (F.drawing.x_lt e).ne
    rcases he with he | he
    · have h5 : F.drawing.other u e = F.drawing.r e := by simp [Drawing.other, he]
      have h6 : F.drawing.l e ≠ F.drawing.r e := fun h => hx (by rw [h])
      rw [h5, Drawing.other, ite_eq_right h6, he]
    · have h6 : F.drawing.l e ≠ u := fun h => hx (by rw [h, he])
      have h5 : F.drawing.other u e = F.drawing.l e := by rw [Drawing.other, ite_eq_right h6]
      rw [h5, Drawing.other, ite_eq_left rfl, he]
  exact ⟨g, e, h1, e1, e2⟩

lemma Face.unique {u v w w' : Node n} (h : F.Face u v w) (h' : F.Face u v w') : w = w' := by
  obtain ⟨e, f, hn, he, rfl⟩ := h
  obtain ⟨e', f', hn', he', rfl⟩ := h'
  obtain rfl := F.other_inj (F.next_ends hn).1 (F.next_ends hn').1 (he.trans he'.symm)
  rw [hn.unique hn']

lemma Face.unique_prev {u v v' w : Node n} (h : F.Face u v w) (h' : F.Face u v' w) : v = v' := by
  obtain ⟨e, f, hn, rfl, he⟩ := h
  obtain ⟨e', f', hn', rfl, he'⟩ := h'
  obtain rfl := F.other_inj (F.next_ends hn).2 (F.next_ends hn').2 (he.trans he'.symm)
  rw [hn.unique_prev hn']

lemma Face.adj {u v w : Node n} (h : F.Face u v w) : P.Adj u v ∧ P.Adj u w := by
  obtain ⟨e, f, hn, rfl, rfl⟩ := h
  exact ⟨(F.other_spec (F.next_ends hn).1).1, (F.other_spec (F.next_ends hn).2).1⟩

/-- A disc has contacts on both sides. -/
lemma disc_both (hP : P.Optimal) (i : Fin n) :
    (∃ e, F.drawing.l e = .inr i) ∧ (∃ e, F.drawing.r e = .inr i) := by
  have hi := F.ctr_lt i
  constructor
  · refine F.hasRight hP (.inr i) (.inl (F.b + 1)) (neg_lt_neg ?_)
    change dot F.d (P.ctr i) < F.nx (.inl (F.b + 1)); rw [nx_b1]; exact hi.2
  · refine F.hasLeft hP (.inr i) (.inl F.b) ?_
    change F.nx (.inl F.b) < dot F.d (P.ctr i); rw [nx_b]; exact hi.1

lemma Face.exists_next (hP : P.Optimal) {i : Fin n} {v : Node n} (h : P.Adj (.inr i) v) :
    ∃ w, F.Face (.inr i) v w := by
  obtain ⟨e, he, rfl⟩ := F.exists_edge h
  obtain ⟨f, hf⟩ := Drawing.exists_next (F.disc_both hP i).1 (F.disc_both hP i).2 (F.sees_disc i) he
  exact ⟨_, e, f, hf, rfl, rfl⟩

lemma Face.exists_prev (hP : P.Optimal) {i : Fin n} {v : Node n} (h : P.Adj (.inr i) v) :
    ∃ w, F.Face (.inr i) w v := by
  obtain ⟨f, hf, rfl⟩ := F.exists_edge h
  obtain ⟨e, he⟩ := Drawing.exists_prev (F.disc_both hP i).1 (F.disc_both hP i).2 (F.sees_disc i) hf
  exact ⟨_, e, f, he, rfl, rfl⟩

/-! ### The outer triangle -/

/-- The left part of the floor, the right part of the floor, and the roof. -/
noncomputable def floor₁ : F.Edge :=
  ⟨(.inl F.b, .inl (F.b + 1)), by have := F.M_pos; rw [nx_b, nx_b1]; linarith, F.b_ne_b1⟩
noncomputable def floor₂ : F.Edge :=
  ⟨(.inl (F.b + 1), .inl (F.b + 2)), by rw [nx_b1, nx_b2]; linarith, F.b1_ne_b2⟩
noncomputable def roof : F.Edge :=
  ⟨(.inl F.b, .inl (F.b + 2)), by have := F.M_pos; rw [nx_b, nx_b2]; linarith, F.b_ne_b2⟩

lemma hgt_floor₁ (s : ℝ) : F.drawing.h F.floor₁ s = -F.K := by
  change F.hgt (.inl F.b) (.inl (F.b + 1)) s = _; simp [hgt, F.b1_ne_b2]
lemma hgt_floor₂ (s : ℝ) : F.drawing.h F.floor₂ s = -F.K := by
  change F.hgt (.inl (F.b + 1)) (.inl (F.b + 2)) s = _; simp [hgt, F.b_ne_b1.symm]
lemma hgt_roof (s : ℝ) : F.drawing.h F.roof s = F.K := by
  change F.hgt (.inl F.b) (.inl (F.b + 2)) s = _; simp [hgt]

/-- All edges lie between the floor and the roof. -/
lemma hgt_range (e : F.Edge) {s : ℝ} (h1 : F.nx e.1.1 < s) (h2 : s < F.nx e.1.2) :
    -F.K ≤ F.drawing.h e s ∧ F.drawing.h e s ≤ F.K := by
  have hK := F.K_pos
  change -F.K ≤ F.hgt e.1.1 e.1.2 s ∧ F.hgt e.1.1 e.1.2 s ≤ F.K
  rcases F.edge_cases e.2.1 e.2.2 with ⟨i, q, c⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · have := c.bound h1.le h2.le; exact ⟨this.1.le, this.2.le⟩
  all_goals rw [h]; constructor <;> linarith

lemma not_lt_floor {e f : F.Edge} (hf : ∀ s, F.drawing.h f s = -F.K) : ¬ F.drawing.Lt e f := by
  rintro ⟨s, h1, h2, -, -, h⟩
  rw [hf] at h; exact absurd h (not_lt.2 (F.hgt_range e h1 h2).1)

lemma not_roof_lt (e : F.Edge) : ¬ F.drawing.Lt F.roof e := by
  rintro ⟨s, -, -, h1, h2, h⟩
  rw [hgt_roof] at h; exact absurd h (not_lt.2 (F.hgt_range e h1 h2).2)

lemma sees_b1 : F.drawing.Sees (.inl (F.b + 1), true) := by
  have hM := F.M_pos
  have hK := F.K_pos
  refine ⟨F.roof, ?_, ?_, ?_⟩
  · change F.nx (.inl F.b) < F.nx (.inl (F.b + 1)); rw [nx_b, nx_b1]; linarith
  · change F.nx (.inl (F.b + 1)) < F.nx (.inl (F.b + 2)); rw [nx_b1, nx_b2]; linarith
  · rw [hgt_roof]; change -F.K < F.K; linarith

/-- The inner side of each edge of the outer triangle bounds a face. -/
lemma Face.exists_side (s : Fin 3) : ∃ w, F.Face (.inl s) (.inl (s + 1)) w := by
  have hM := F.M_pos
  have hK := F.K_pos
  have h31 : ∀ b : Fin 3, b + 1 + 1 = b + 2 ∧ b + 2 + 1 = b := by decide
  rcases F.side_cases s with rfl | rfl | rfl
  · have hlt : F.drawing.Lt F.floor₁ F.roof := by
      refine ⟨0, ?_, ?_, ?_, ?_, by rw [hgt_floor₁, hgt_roof]; linarith⟩
      · change F.nx (.inl F.b) < 0; rw [nx_b]; linarith
      · change 0 < F.nx (.inl (F.b + 1)); rw [nx_b1]; linarith
      · change F.nx (.inl F.b) < 0; rw [nx_b]; linarith
      · change 0 < F.nx (.inl (F.b + 2)); rw [nx_b2]; linarith
    obtain ⟨f, hf⟩ := Drawing.exists_corner_above (D := F.drawing) (e := F.floor₁) (g := F.roof) rfl hlt
    exact ⟨_, F.floor₁, f, .rr hf hf.1.symm, by simp [Drawing.other, drawing, floor₁], rfl⟩
  · obtain ⟨f, hf, hf'⟩ := Drawing.exists_top_r (D := F.drawing) (v := .inl (F.b + 1)) ⟨F.floor₁, rfl⟩
    refine ⟨_, F.floor₂, f, .up rfl (fun g hg hlt => ?_) hf hf' F.sees_b1, ?_, rfl⟩
    · -- the only edge from `b + 1` to the right is the floor
      have hx := F.drawing.x_lt g
      have h1 : g.1.1 = .inl (F.b + 1) := hg
      rcases F.edge_cases g.2.1 g.2.2 with ⟨i, q, c⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩
      · rcases c.2.2 with ⟨h, -⟩ | ⟨-, h⟩
        · rw [h1] at h; exact absurd h (by simp)
        · have h5 := g.2.1
          rw [h1, h, nx_b1] at h5
          exact absurd (F.ctr_lt i).2 (not_lt.2 (le_of_lt h5))
      · rw [h1] at h; exact F.b_ne_b1 (Sum.inl_injective h).symm
      · rw [h1] at h; exact F.b_ne_b1 (Sum.inl_injective h).symm
      · exact hlt.ne (Subtype.ext (Prod.ext h1.symm h.symm))
    · simp [Drawing.other, drawing, floor₂, (h31 F.b).1]
  · have hlt : F.drawing.flipX.Lt F.floor₂ F.roof := by
      refine Drawing.flipX_lt.2 ⟨F.M + 1 / 2, ?_, ?_, ?_, ?_, by rw [hgt_floor₂, hgt_roof]; linarith⟩
      · change F.nx (.inl (F.b + 1)) < _; rw [nx_b1]; linarith
      · change _ < F.nx (.inl (F.b + 2)); rw [nx_b2]; linarith
      · change F.nx (.inl F.b) < _; rw [nx_b]; linarith
      · change _ < F.nx (.inl (F.b + 2)); rw [nx_b2]; linarith
    obtain ⟨f, hf⟩ := Drawing.exists_corner (D := F.drawing.flipX) (f := F.roof) (g := F.floor₂) rfl hlt
    refine ⟨_, F.roof, f, .ll hf rfl, ?_, rfl⟩
    have := F.b_ne_b2
    simp [Drawing.other, drawing, roof, (h31 F.b).2, this]

/-- The outer side of the outer triangle bounds no face. -/
lemma Face.no_outer (s : Fin 3) (w : Node n) : ¬ F.Face (.inl (s + 1)) (.inl s) w := by
  have hM := F.M_pos
  have h31 : ∀ b : Fin 3, b + 1 + 1 = b + 2 ∧ b + 2 + 1 = b := by decide
  have nosee : ∀ {p}, F.drawing.Sees p → (∀ i, p.1 ≠ .inr i) → p = (.inl (F.b + 1), true) := fun h h' =>
    (F.sees_cases h).resolve_left fun ⟨i, hi⟩ => h' i hi
  rintro ⟨e, f, hn, he, -⟩
  obtain ⟨hends, -⟩ := F.next_ends hn
  rcases F.side_cases s with rfl | rfl | rfl
  · obtain rfl : e = F.floor₁ := F.other_inj hends (Or.inr rfl) (he.trans (by
      simp [Drawing.other, drawing, floor₁, F.b_ne_b1]))
    cases hn with
    | rr hc hl => exact F.b_ne_b1 (Sum.inl_injective (hc.1.trans hl))
    | ll hc hr => exact F.not_lt_floor F.hgt_floor₁ (Drawing.flipX_lt.1 hc.2.1)
    | up h1 => exact F.b_ne_b1 (Sum.inl_injective h1)
    | down _ _ _ _ h5 => simpa using nosee h5 (by simp)
  · rw [(h31 F.b).1] at hn hends he
    obtain rfl : e = F.floor₂ := F.other_inj hends (Or.inr rfl) (he.trans (by
      simp [Drawing.other, drawing, floor₂, F.b1_ne_b2]))
    cases hn with
    | rr hc hl => exact F.b1_ne_b2 (Sum.inl_injective (hc.1.trans hl))
    | ll hc hr => exact F.not_lt_floor F.hgt_floor₂ (Drawing.flipX_lt.1 hc.2.1)
    | up h1 => exact F.b1_ne_b2 (Sum.inl_injective h1)
    | down _ _ _ _ h5 => simpa using nosee h5 (by simp)
  · rw [(h31 F.b).2] at hn hends he
    obtain rfl : e = F.roof := F.other_inj hends (Or.inl rfl) (he.trans (by
      simp [Drawing.other, drawing, roof]))
    cases hn with
    | rr hc hl => exact F.not_roof_lt _ hc.2.1
    | ll hc hr => exact F.b_ne_b2 (Sum.inl_injective hr).symm
    | up _ _ _ _ h5 => have := nosee h5 (by simp); simp [F.b_ne_b1] at this
    | down h1 => exact F.b_ne_b2 (Sum.inl_injective h1).symm

/-! ### The angle sum -/

lemma Face.ang_pos (hP : P.Optimal) {i : Fin n} {v w : Node n} (h : F.Face (.inr i) v w) : 0 < P.ang i v w := by
  obtain ⟨e, f, hn, rfl, rfl⟩ := h
  obtain ⟨k, -, g0, g1⟩ := F.next_gap hP hn
  obtain ⟨he, hf⟩ := F.next_ends hn
  rw [(F.ang_eq (F.other_spec he).1 (F.other_spec hf).1 rfl g0 g1).1]; exact g0

/-- **The angles around a disc add up to a full turn**: the gaps telescope, because the successor map permutes the
set, and exactly one step passes the starting direction. -/
lemma Face.angles (hP : P.Optimal) (i : Fin n) (S : Finset (Node n × Node n)) (hne : S.Nonempty)
    (hS : ∀ p ∈ S, F.Face (.inr i) p.1 p.2) (hcl : ∀ p ∈ S, ∃ q ∈ S, q.1 = p.2) :
    ∑ p ∈ S, P.ang i p.1 p.2 = 2 * π := by
  classical
  -- the step over the bottom
  obtain ⟨e₀, he₀, hmin₀⟩ := Drawing.exists_bot_r (F.disc_both hP i).2
  obtain ⟨f₀, hf₀, hminf⟩ := Drawing.exists_bot (F.disc_both hP i).1
  set p₀ : Node n × Node n := (F.drawing.other (.inr i) e₀, F.drawing.other (.inr i) f₀) with hp₀
  have hterm : ∀ p ∈ S, P.ang i p.1 p.2
      = F.dir i p.2 - F.dir i p.1 + (if p = p₀ then 2 * π else 0) := by
    intro p hp
    obtain ⟨e, f, hn, h1, h2⟩ := hS p hp
    obtain ⟨k, hk, g0, g1⟩ := F.next_gap hP hn
    obtain ⟨he, hf⟩ := F.next_ends hn
    have hv := (F.other_spec he).1
    have hw := (F.other_spec hf).1
    have h3 := (F.ang_eq hv hw rfl g0 g1).1
    rw [← h1, ← h2, h3]
    congr 1
    have : p = p₀ ↔ (F.drawing.r e = .inr i ∧ F.drawing.l f = .inr i) := by
      constructor
      · intro hpp
        have e1 : e = e₀ := F.other_inj he (Or.inr he₀) (h1.trans (congrArg Prod.fst hpp))
        have e2 : f = f₀ := F.other_inj hf (Or.inl hf₀) (h2.trans (congrArg Prod.snd hpp))
        rw [e1, e2]; exact ⟨he₀, hf₀⟩
      · rintro ⟨h4, h5⟩
        have no : ∀ g : F.Edge, ¬ (F.drawing.l g = .inr i ∧ F.drawing.r g = .inr i) := fun g hg => by
          have := F.drawing.x_lt g; rw [hg.1, hg.2] at this; exact lt_irrefl _ this
        cases hn with
        | rr hc hl => exact absurd ⟨hc.1.trans hl, h4⟩ (no e)
        | ll hc hr => exact absurd ⟨h5, Eq.trans hc.1 hr⟩ (no f)
        | up h6 => exact absurd ⟨h6, h4⟩ (no e)
        | down _ h7 _ h8 =>
          have e1 : e = e₀ := by
            by_contra hne
            rcases Drawing.lt_or_lt_of_r hne (h4.trans he₀.symm) with H | H
            · exact hmin₀ _ h4 H
            · exact h7 _ he₀ H
          have e2 : f = f₀ := by
            by_contra hne
            rcases Drawing.lt_or_lt_of_l hne (h5.trans hf₀.symm) with H | H
            · exact hminf _ h5 H
            · exact h8 _ hf₀ H
          rw [hp₀, ← e1, ← e2]; exact Prod.ext h1.symm h2.symm
    rw [hk]
    by_cases hc : p = p₀
    · rw [ite_eq_left hc, ite_eq_left (this.1 hc)]; push_cast; ring
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (this.2 h))]; push_cast; ring
  -- the successor permutes `S`
  have hperm : ∑ p ∈ S, F.dir i p.2 = ∑ p ∈ S, F.dir i p.1 := by
    choose! σ hσ hσ' using hcl
    have hinj : Set.InjOn σ S := fun p hp q hq hpq => by
      have h2 : p.2 = q.2 := by rw [← hσ' p hp, ← hσ' q hq, hpq]
      have h1 := hS p hp
      rw [h2] at h1
      exact Prod.ext (Face.unique_prev F h1 (hS q hq)) h2
    have himg : S.image σ = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hσ) (Finset.card_image_of_injOn hinj).ge
    calc ∑ p ∈ S, F.dir i p.2 = ∑ p ∈ S, F.dir i (σ p).1 := Finset.sum_congr rfl fun p hp => by rw [hσ' p hp]
      _ = ∑ q ∈ S.image σ, F.dir i q.1 := (Finset.sum_image (f := fun q => F.dir i q.1) hinj).symm
      _ = _ := by rw [himg]
  have hsum : ∑ p ∈ S, P.ang i p.1 p.2 = if p₀ ∈ S then 2 * π else 0 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hperm, sub_self, zero_add,
      Finset.sum_ite_eq' S p₀]
  have hpos : 0 < ∑ p ∈ S, P.ang i p.1 p.2 := Finset.sum_pos (fun p hp => Face.ang_pos F hP (hS p hp)) hne
  rw [hsum] at hpos ⊢
  by_cases h : p₀ ∈ S
  · rw [ite_eq_left h]
  · rw [ite_eq_right h] at hpos; exact absurd hpos (lt_irrefl _)

/-- A non-empty set of neighbours of a disc that is closed under passing to the next neighbour contains all. -/
lemma Face.all_of_closed (hP : P.Optimal) (i : Fin n) (N : Node n → Prop) (hne : ∃ v, P.Adj (.inr i) v ∧ N v)
    (hN : ∀ {v w}, N v → F.Face (.inr i) v w → N w) {v : Node n} (hv : P.Adj (.inr i) v) : N v := by
  classical
  let U := (Finset.univ : Finset (Node n × Node n)).filter (fun p => F.Face (.inr i) p.1 p.2)
  let S := U.filter (fun p => N p.1)
  have hU : ∀ p ∈ U, F.Face (.inr i) p.1 p.2 := fun p hp => (Finset.mem_filter.1 hp).2
  have mem : ∀ {v w}, F.Face (.inr i) v w → (v, w) ∈ U := fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have hclU : ∀ p ∈ U, ∃ q ∈ U, q.1 = p.2 := fun p hp => by
    obtain ⟨w, hw⟩ := Face.exists_next F hP (Face.adj F (hU p hp)).2
    exact ⟨(p.2, w), mem hw, rfl⟩
  have hclS : ∀ p ∈ S, ∃ q ∈ S, q.1 = p.2 := fun p hp => by
    obtain ⟨hp, hNp⟩ := Finset.mem_filter.1 hp
    obtain ⟨w, hw⟩ := Face.exists_next F hP (Face.adj F (hU p hp)).2
    exact ⟨(p.2, w), Finset.mem_filter.2 ⟨mem hw, hN hNp (hU p hp)⟩, rfl⟩
  obtain ⟨v₀, hv₀, hNv₀⟩ := hne
  obtain ⟨w₀, hw₀⟩ := Face.exists_next F hP hv₀
  have h1 := Face.angles F hP i S ⟨(v₀, w₀), Finset.mem_filter.2 ⟨mem hw₀, hNv₀⟩⟩
    (fun p hp => hU p (Finset.mem_filter.1 hp).1) hclS
  have h2 := Face.angles F hP i U ⟨_, mem hw₀⟩ hU hclU
  by_contra hnv
  obtain ⟨w, hw⟩ := Face.exists_next F hP hv
  have hlt : ∑ p ∈ S, P.ang i p.1 p.2 < ∑ p ∈ U, P.ang i p.1 p.2 :=
    Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (mem hw)
      (fun h => hnv (Finset.mem_filter.1 h).2) (Face.ang_pos F hP hw)
      (fun p hp _ => (Face.ang_pos F hP (hU p hp)).le)
  linarith

/-- **Every disc is reached from the sides through faces and contacts.** Otherwise the leftmost disc not reached
touches a side on its left; but all discs touching the leftmost side are reached one after the other. -/
lemma Face.connected (hP : P.Optimal) (D : Node n → Node n → Prop) (hD : ∀ {u v}, D u v → P.Adj u v)
    (h0 : ∀ s, D (.inl s) (.inl (s + 1)))
    (h1 : ∀ {u v w}, D u v → F.Face u v w → D v w ∧ D w u)
    (h2 : ∀ {u v}, D u v → (∀ s, ¬ (u = .inl s ∧ v = .inl (s + 1))) → D v u) : ∀ i, ∃ v, D v (.inr i) := by
  classical
  have hrev : ∀ {v i}, D v (.inr i) → D (.inr i) v := fun h => h2 h fun s hs => by simp at hs
  -- all contacts of a reached disc are reached
  have hdisc : ∀ {i v v'}, D v (.inr i) → P.Adj (.inr i) v' → D (.inr i) v' := fun h ha' =>
    Face.all_of_closed F hP _ (fun v => D (.inr _) v) ⟨_, (hD h).symm, hrev h⟩
      (fun hv hw => hrev (h1 hv hw).2) ha'
  -- all discs touching the leftmost side are reached
  have hside : ∀ g : F.Edge, F.drawing.l g = .inl F.b → ∀ i, F.drawing.r g = .inr i → D (.inl F.b) (.inr i) := by
    intro g hg i hi
    by_contra hnot
    obtain ⟨s, hs, hs'⟩ := F.drawing.exists_common (.inl F.b)
    let U := (Finset.univ : Finset F.Edge).filter fun e =>
      F.drawing.l e = .inl F.b ∧ D (.inl F.b) (F.drawing.r e) ∧ F.drawing.Lt e g
    have hfl : F.drawing.Lt F.floor₁ g := by
      refine (Drawing.lt_or_lt_of_l (fun e => ?_) (Eq.symm hg)).resolve_right (F.not_lt_floor F.hgt_floor₁)
      rw [← e] at hi
      exact absurd hi (by simp [drawing, floor₁])
    obtain ⟨e, he, hmax⟩ := U.exists_max_image (fun e => F.drawing.h e s)
      ⟨F.floor₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, h0 F.b, hfl⟩⟩
    obtain ⟨-, hel, hed, heg⟩ := Finset.mem_filter.1 he
    obtain ⟨f, hf⟩ := Drawing.exists_corner_above (hg.trans hel.symm) heg
    have hfl' : F.drawing.l f = .inl F.b := hf.1.symm.trans hel
    have hface : F.Face (.inl F.b) (F.drawing.r e) (F.drawing.r f) :=
      ⟨e, f, .rr hf hfl', by simp [Drawing.other, hel], by simp [Drawing.other, hfl']⟩
    have key : F.drawing.r f ≠ .inl (F.b + 2) → D (.inl F.b) (F.drawing.r f) := fun hne =>
      h2 (h1 hed hface).2 fun s ⟨e1, e2⟩ => hne (by
        have : ∀ b s : Fin 3, b = s + 1 → s = b + 2 := by decide
        rw [e1, this _ _ (Sum.inl_injective e2)])
    by_cases hfg : f = g
    · rw [hfg, hi] at key; exact hnot (key (by simp))
    · have hlt : F.drawing.Lt f g := (Drawing.lt_or_lt_of_l hfg (hfl'.trans hg.symm)).resolve_right
        (hf.2.2 g (hg.trans hfl'.symm) heg)
      have hne : F.drawing.r f ≠ .inl (F.b + 2) := fun h => by
        have : f = F.roof := Subtype.ext (Prod.ext hfl' h)
        rw [this] at hlt; exact F.not_roof_lt _ hlt
      have hmem : f ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hfl', key hne, hlt⟩
      exact absurd (hmax f hmem) (not_le.2 (hf.2.1.all (hel ▸ hs) (hs' _ hel) (hfl' ▸ hs) (hs' _ hfl')))
  by_contra hcon
  push Not at hcon
  let R := (Finset.univ : Finset (Fin n)).filter fun i => ∀ v, ¬ D v (.inr i)
  obtain ⟨i, hi, hmin⟩ := R.exists_min_image (fun i => F.nx (.inr i))
    (hcon.imp fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  have hi := (Finset.mem_filter.1 hi).2
  obtain ⟨-, e, he⟩ := F.disc_both hP i
  have hx : F.nx (F.drawing.l e) < F.nx (F.drawing.r e) := e.2.1
  have hadj : P.Adj (F.drawing.l e) (.inr i) := he ▸ e.2.2
  rw [he] at hx
  rcases hq : F.drawing.l e with k | j
  · rw [hq] at hx
    have hM := F.M_pos
    have hr := (F.ctr_lt i).2
    rcases F.side_cases k with rfl | rfl | rfl
    · exact hi _ (hside e hq i he)
    · rw [nx_b1] at hx; exact absurd hx hr.asymm
    · rw [nx_b2] at hx; simp only [nx] at hx; linarith
  · rw [hq] at hx hadj
    have hj : ∃ v, D v (.inr j) := by
      by_contra h
      push Not at h
      exact absurd (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hx)
    obtain ⟨v, hv⟩ := hj
    exact hi _ (hdisc hv hadj)

include F in
/-- At most `3 n + 3` contacts. -/
lemma Face.card_le (hP : P.Optimal) (S : Finset (Node n × Node n)) (hS : ∀ p ∈ S, P.Adj p.1 p.2) :
    S.card ≤ 6 * n + 6 := by
  classical
  let U : Finset (Node n × Node n) := (Finset.univ : Finset F.Edge).image Subtype.val
  have hU : U.card ≤ 3 * n + 3 := Finset.card_image_le.trans (Finset.card_univ.le.trans (F.card_edge_le hP))
  have hsub : S ⊆ U ∪ U.image Prod.swap := by
    intro p hp
    have ha := hS p hp
    by_cases hlt : F.nx p.1 < F.nx p.2
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨p, hlt, ha⟩, Finset.mem_univ _, rfl⟩)
    · have hlt : F.nx p.2 < F.nx p.1 := lt_of_le_of_ne (not_lt.1 hlt) fun e => ha.ne (F.nx_injective e).symm
      exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨p.swap, Finset.mem_image.2 ⟨⟨p.swap, hlt, ha.symm⟩, Finset.mem_univ _, rfl⟩, Prod.swap_swap p⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le U (U.image Prod.swap)
  have h3 : (U.image Prod.swap).card ≤ U.card := Finset.card_image_le
  omega

end Frame

/-- **The contact graph of an optimal packing with positive radii is a triangulation** of the outer triangle formed
by the three sides, and the angles around every disc add up to `2 π`. -/
theorem exists_triangulation (hP : P.Optimal) (hr : ∀ i, 0 < (P.disc i).r) : Nonempty (Triangulation P) := by
  obtain ⟨F⟩ := Frame.exists P hr
  refine ⟨{ Face := F.Face
            cyc := fun h => Frame.Face.cyc F hP h
            unique := fun h h' => Frame.Face.unique F h h'
            adj := fun h => (Frame.Face.adj F h).1
            next := fun h => Frame.Face.exists_next F hP h
            prev := fun h => Frame.Face.exists_prev F hP h
            side := Frame.Face.exists_side F
            outer := Frame.Face.no_outer F
            turn := ?_
            angles := Frame.Face.angles F hP
            connected := fun D hD h0 h1 h2 => Frame.Face.connected F hP D hD h0 h1 h2
            card_le := Frame.Face.card_le F hP }⟩
  rintro i v w ⟨e, f, hn, rfl, rfl⟩
  obtain ⟨k, -, g0, g1⟩ := F.next_gap hP hn
  obtain ⟨he, hf⟩ := F.next_ends hn
  exact (F.ang_eq (F.other_spec he).1 (F.other_spec hf).1 rfl g0 g1).2

end Packing

end Malfatti
