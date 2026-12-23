import Modules.Rigidity.Count
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Contact curves do not cross

The nodes of a packing are the three sides and the `n` discs. Every node `v` has a **gauge**: the signed
distance `|p - c| - r` for a disc, and `1 - ⟪u, p⟫` for a side. For two nodes that are not both sides,
`gauge v p + gauge w p ≥ 0` everywhere (`gauge_add_nonneg`). If they touch, there is equality along the
contact curve: the segment between two centres, or the ray from a centre through the touching point of a side.

Conversely, equality at a point `p` different from the centre `c` of disc `i` says that `p` lies in the direction
of the other node (`gauge_dir`), and different nodes lie in different directions (`gauge_unique`). If two contact
curves `{i, q}` and `{j, q'}` met at `p`, adding the two equalities and pairing `i` with `q'` and `j` with `q`
would put `q` and `q'` in the same direction from `i`.
-/

namespace Malfatti

open Triangle Variational

/-- The nodes of a packing of `n` discs: the three sides and the discs. -/
abbrev Node (n : ℕ) := Fin 3 ⊕ Fin n

namespace Packing

variable {T : Triangle} {n : ℕ} (P : Packing T n)

/-- Two nodes are adjacent when they touch; two different sides always count as adjacent. -/
def Adj : Node n → Node n → Prop
  | .inl s, .inl s' => s ≠ s'
  | .inl s, .inr i => TouchesSide T (P.disc i) s
  | .inr i, .inl s => TouchesSide T (P.disc i) s
  | .inr i, .inr j => i ≠ j ∧ Touches (P.disc i) (P.disc j)

lemma Adj.symm {P : Packing T n} {v w : Node n} (h : P.Adj v w) : P.Adj w v := by
  rcases v with s | i <;> rcases w with s' | j
  · exact Ne.symm h
  · exact h
  · exact h
  · refine ⟨h.1.symm, ?_⟩
    have := h.2; unfold Touches at *; linarith

lemma Adj.ne {P : Packing T n} {v w : Node n} (h : P.Adj v w) : v ≠ w := by
  rintro rfl
  rcases v with s | i
  · exact h rfl
  · exact h.1 rfl

/-- Distance from a point to the centre of disc `i`. -/
noncomputable def cdist (i : Fin n) (p : ℝ × ℝ) : ℝ :=
  √((p.1 - (P.disc i).x) ^ 2 + (p.2 - (P.disc i).y) ^ 2)

lemma cdist_nonneg (i : Fin n) (p : ℝ × ℝ) : 0 ≤ P.cdist i p := Real.sqrt_nonneg _

lemma cdist_sq (i : Fin n) (p : ℝ × ℝ) :
    P.cdist i p ^ 2 = (p.1 - (P.disc i).x) ^ 2 + (p.2 - (P.disc i).y) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The gauge of a node: signed distance to the disc, or to the side line (positive inside the triangle). -/
noncomputable def gauge : Node n → ℝ × ℝ → ℝ
  | .inl s, p => 1 - dot (T.normal s) p
  | .inr i, p => P.cdist i p - (P.disc i).r

lemma normal_sq (T : Triangle) (s : Fin 3) : (T.normal s).1 ^ 2 + (T.normal s).2 ^ 2 = 1 := by
  have := T.dot_normal_self s
  unfold dot at this; linarith

/-- `⟪u, v⟫ ≤ |v|` for a unit vector `u`, with `|v|` given by its square. -/
lemma dot_le_of_sq {u v : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) {A : ℝ} (hA : 0 ≤ A)
    (hv : A ^ 2 = v.1 ^ 2 + v.2 ^ 2) : dot u v ≤ A := by
  refine abs_le_of_sq_le_sq' ?_ hA |>.2
  unfold dot
  nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]

/-- Equality in the triangle inequality: if `|v| = A`, `|w| = B` and `|v + w| ≥ A + B`, then `B v = A w`. -/
lemma parallel_of_sum {v w : ℝ × ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : A ^ 2 = v.1 ^ 2 + v.2 ^ 2) (hw : B ^ 2 = w.1 ^ 2 + w.2 ^ 2)
    (h : (A + B) ^ 2 ≤ (v.1 + w.1) ^ 2 + (v.2 + w.2) ^ 2) :
    B * v.1 = A * w.1 ∧ B * v.2 = A * w.2 := by
  have h1 : A * B ≤ v.1 * w.1 + v.2 * w.2 := by nlinarith
  have h2 : (B * v.1 - A * w.1) ^ 2 + (B * v.2 - A * w.2) ^ 2 ≤ 0 := by
    have : (B * v.1 - A * w.1) ^ 2 + (B * v.2 - A * w.2) ^ 2
        = 2 * (A * B) * (A * B - (v.1 * w.1 + v.2 * w.2)) := by
      linear_combination (-(B ^ 2)) * hv - A ^ 2 * hw
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  constructor <;> nlinarith [sq_nonneg (B * v.1 - A * w.1), sq_nonneg (B * v.2 - A * w.2)]

/-- **Two gauges add up to at least zero**, unless both nodes are sides. Here for a disc and any other node. -/
lemma gauge_add_nonneg {i : Fin n} {q : Node n} (hq : q ≠ .inr i) (p : ℝ × ℝ) :
    0 ≤ P.gauge (.inr i) p + P.gauge q p := by
  have hA := P.cdist_nonneg i p
  have hA2 := P.cdist_sq i p
  rcases q with s | j
  · have h1 := dot_le_of_sq (u := T.normal s) (v := (p.1 - (P.disc i).x, p.2 - (P.disc i).y))
      (normal_sq T s) hA hA2
    have h2 := P.inside i s
    simp only [gauge, dot, Disc.centre] at *
    linarith
  · have hB := P.cdist_nonneg j p
    have hB2 := P.cdist_sq j p
    have hij : i ≠ j := fun h => hq (by rw [h])
    have h := P.noOverlap hij
    simp only [Disc.NoOverlap] at h
    simp only [gauge]
    by_contra hlt
    push Not at hlt
    have hr := P.radius_nonneg i
    have hr' := P.radius_nonneg j
    -- `|c_i - c_j| ≤ A + B < r_i + r_j`
    have hsum : (P.cdist i p + P.cdist j p) ^ 2 < ((P.disc i).r + (P.disc j).r) ^ 2 := by
      apply pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have htri : ((P.disc i).x - (P.disc j).x) ^ 2 + ((P.disc i).y - (P.disc j).y) ^ 2
        ≤ (P.cdist i p + P.cdist j p) ^ 2 := by
      have hcs : -((p.1 - (P.disc i).x) * (p.1 - (P.disc j).x) + (p.2 - (P.disc i).y) * (p.2 - (P.disc j).y))
          ≤ P.cdist i p * P.cdist j p := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, hA2, hB2]
        nlinarith [sq_nonneg ((p.1 - (P.disc i).x) * (p.2 - (P.disc j).y)
          - (p.2 - (P.disc i).y) * (p.1 - (P.disc j).x))]
      nlinarith
    linarith

/-- The vector from the centre of disc `i` towards the node `q`: to the centre of a disc, or the outward normal of
a side. -/
noncomputable def dirVec (i : Fin n) : Node n → ℝ × ℝ
  | .inl s => T.normal s
  | .inr j => ((P.disc j).x - (P.disc i).x, (P.disc j).y - (P.disc i).y)

/-- The length of `dirVec` for touching nodes. -/
noncomputable def dirLen (i : Fin n) : Node n → ℝ
  | .inl _ => 1
  | .inr j => (P.disc i).r + (P.disc j).r

variable {P}

lemma dirVec_sq {i : Fin n} {q : Node n} (h : P.Adj (.inr i) q) :
    (P.dirVec i q).1 ^ 2 + (P.dirVec i q).2 ^ 2 = P.dirLen i q ^ 2 := by
  rcases q with s | j
  · simpa [dirVec, dirLen] using normal_sq T s
  · have := h.2; unfold Touches at this; simp only [dirVec, dirLen]; linarith

lemma dirLen_pos (hr : ∀ i, 0 < (P.disc i).r) (i : Fin n) (q : Node n) : 0 < P.dirLen i q := by
  rcases q with s | j
  · exact one_pos
  · exact add_pos (hr i) (hr j)

/-- **Equality of gauges fixes the direction.** If the gauges of disc `i` and of another node `q` add up to `0` at `p`,
then `p - c_i` points towards `q`, and the two nodes touch. -/
lemma gauge_dir {i : Fin n} {q : Node n} (hq : q ≠ .inr i) {p : ℝ × ℝ}
    (hp : P.gauge (.inr i) p + P.gauge q p = 0) (hpi : 0 < P.cdist i p) :
    P.dirLen i q * (p.1 - (P.disc i).x) = P.cdist i p * (P.dirVec i q).1 ∧
    P.dirLen i q * (p.2 - (P.disc i).y) = P.cdist i p * (P.dirVec i q).2 ∧ P.Adj (.inr i) q := by
  have hA2 := P.cdist_sq i p
  rcases q with s | j
  · have h2 := P.inside i s
    have hu := normal_sq T s
    simp only [gauge, dot, Disc.centre] at hp h2
    set A := P.cdist i p
    set u := T.normal s
    have h3 : A ≤ u.1 * (p.1 - (P.disc i).x) + u.2 * (p.2 - (P.disc i).y) := by linarith
    have h4 : (p.1 - (P.disc i).x - A * u.1) ^ 2 + (p.2 - (P.disc i).y - A * u.2) ^ 2 ≤ 0 := by
      nlinarith
    have h5 : p.1 - (P.disc i).x = A * u.1 := by
      nlinarith [sq_nonneg (p.1 - (P.disc i).x - A * u.1), sq_nonneg (p.2 - (P.disc i).y - A * u.2)]
    have h6 : p.2 - (P.disc i).y = A * u.2 := by
      nlinarith [sq_nonneg (p.1 - (P.disc i).x - A * u.1), sq_nonneg (p.2 - (P.disc i).y - A * u.2)]
    refine ⟨by simpa [dirLen, dirVec] using h5, by simpa [dirLen, dirVec] using h6, ?_⟩
    show TouchesSide T (P.disc i) s
    simp only [TouchesSide, dot, Disc.centre]
    have h7 : u.1 * (p.1 - (P.disc i).x) + u.2 * (p.2 - (P.disc i).y) = A := by
      rw [h5, h6]; linear_combination A * hu
    linarith
  · have hB := P.cdist_nonneg j p
    have hB2 := P.cdist_sq j p
    have hij : i ≠ j := fun h => hq (by rw [h])
    have h := P.noOverlap hij
    simp only [Disc.NoOverlap] at h
    simp only [gauge] at hp
    set A := P.cdist i p
    set B := P.cdist j p
    have hR : (P.disc i).r + (P.disc j).r = A + B := by linarith
    obtain ⟨e1, e2⟩ := parallel_of_sum (v := (p.1 - (P.disc i).x, p.2 - (P.disc i).y))
      (w := ((P.disc j).x - p.1, (P.disc j).y - p.2)) hpi.le hB hA2 (by rw [hB2]; ring)
      (by rw [← hR]; simp only; nlinarith)
    simp only at e1 e2
    simp only [dirLen, dirVec, hR]
    refine ⟨by linear_combination e1, by linear_combination e2, hij, ?_⟩
    unfold Touches
    rw [hR]
    -- `A (c_j - c_i) = (A + B) (p - c_i)`
    have f1 : A * ((P.disc i).x - (P.disc j).x) = -((A + B) * (p.1 - (P.disc i).x)) := by linear_combination e1
    have f2 : A * ((P.disc i).y - (P.disc j).y) = -((A + B) * (p.2 - (P.disc i).y)) := by linear_combination e2
    have : A ^ 2 * ((A + B) ^ 2) = A ^ 2 * (((P.disc i).x - (P.disc j).x) ^ 2 + ((P.disc i).y - (P.disc j).y) ^ 2) := by
      calc A ^ 2 * (A + B) ^ 2
          = (A + B) ^ 2 * ((p.1 - (P.disc i).x) ^ 2 + (p.2 - (P.disc i).y) ^ 2) := by rw [← hA2]; ring
        _ = (A * ((P.disc i).x - (P.disc j).x)) ^ 2 + (A * ((P.disc i).y - (P.disc j).y)) ^ 2 := by
            rw [f1, f2]; ring
        _ = _ := by ring
    exact mul_left_cancel₀ (by positivity) this

/-- Different nodes touching disc `i` lie in different directions. -/
lemma dir_unique (hr : ∀ i, 0 < (P.disc i).r) {i : Fin n} {q q' : Node n} (hq : P.Adj (.inr i) q)
    (hq' : P.Adj (.inr i) q') (h1 : P.dirLen i q' * (P.dirVec i q).1 = P.dirLen i q * (P.dirVec i q').1)
    (h2 : P.dirLen i q' * (P.dirVec i q).2 = P.dirLen i q * (P.dirVec i q').2) : q = q' := by
  -- a disc and a side in the same direction: the disc would cross the side
  have mixed : ∀ {s : Fin 3} {j : Fin n}, P.Adj (.inr i) (.inl s) → P.Adj (.inr i) (.inr j) →
      (P.disc j).x - (P.disc i).x = ((P.disc i).r + (P.disc j).r) * (T.normal s).1 →
      (P.disc j).y - (P.disc i).y = ((P.disc i).r + (P.disc j).r) * (T.normal s).2 → False := by
    intro s j hs _ e1 e2
    have hin := P.inside j s
    have hs : TouchesSide T (P.disc i) s := hs
    have hu := normal_sq T s
    simp only [TouchesSide, dot, Disc.centre] at hs hin
    have : (T.normal s).1 * ((P.disc j).x - (P.disc i).x) + (T.normal s).2 * ((P.disc j).y - (P.disc i).y)
        = (P.disc i).r + (P.disc j).r := by
      rw [e1, e2]; linear_combination ((P.disc i).r + (P.disc j).r) * hu
    linarith [hr j]
  rcases q with s | j <;> rcases q' with s' | k
  · -- two sides
    by_contra hne
    have hss : s ≠ s' := fun h => hne (by rw [h])
    simp only [dirLen, dirVec, one_mul] at h1 h2
    have hz : cross (T.normal s) (T.normal s') = 0 := by unfold cross; rw [h1, h2]; ring
    rcases fin3_ne_cases hss with rfl | rfl
    · rw [T.cross_normal_succ] at hz; exact (sin4_pos (T.pos _) (T.lt_one _)).ne' hz
    · have hs := T.cross_normal_succ s'
      have : cross (T.normal s') (T.normal (s' + 1)) = 0 := by unfold cross at *; linarith
      rw [this] at hs
      exact (sin4_pos (T.pos _) (T.lt_one _)).ne hs
  · simp only [dirLen, dirVec, one_mul] at h1 h2
    exact (mixed hq hq' h1.symm h2.symm).elim
  · simp only [dirLen, dirVec, one_mul] at h1 h2
    exact (mixed hq' hq h1 h2).elim
  · -- two discs: `|c_j - c_k| = |r_j - r_k|`
    by_contra hne
    have hjk : j ≠ k := fun h => hne (by rw [h])
    have hno := P.noOverlap hjk
    have hj := dirVec_sq hq
    simp only [Disc.NoOverlap] at hno
    simp only [dirLen, dirVec] at h1 h2 hj
    have ri := hr i; have rj := hr j; have rk := hr k
    set a := (P.disc j).x - (P.disc i).x
    set b := (P.disc j).y - (P.disc i).y
    set R := (P.disc i).r + (P.disc j).r with hR
    set R' := (P.disc i).r + (P.disc k).r with hR'
    have hRpos : 0 < R := by positivity
    have e1 : R * ((P.disc j).x - (P.disc k).x) = (R - R') * a := by
      have : (P.disc j).x - (P.disc k).x = a - ((P.disc k).x - (P.disc i).x) := by ring
      rw [this]; linear_combination h1
    have e2 : R * ((P.disc j).y - (P.disc k).y) = (R - R') * b := by
      have : (P.disc j).y - (P.disc k).y = b - ((P.disc k).y - (P.disc i).y) := by ring
      rw [this]; linear_combination h2
    have e3 : R ^ 2 * (((P.disc j).x - (P.disc k).x) ^ 2 + ((P.disc j).y - (P.disc k).y) ^ 2)
        = R ^ 2 * (R - R') ^ 2 := by
      calc _ = (R * ((P.disc j).x - (P.disc k).x)) ^ 2 + (R * ((P.disc j).y - (P.disc k).y)) ^ 2 := by ring
        _ = (R - R') ^ 2 * (a ^ 2 + b ^ 2) := by rw [e1, e2]; ring
        _ = _ := by rw [hj]; ring
    have e4 := mul_left_cancel₀ (by positivity : R ^ 2 ≠ 0) e3
    have e5 : R - R' = (P.disc j).r - (P.disc k).r := by rw [hR, hR']; ring
    rw [e4, e5] at hno
    nlinarith [mul_pos rj rk]

/-- **At most one contact curve leaves disc `i` through a given point.** -/
theorem gauge_unique (hr : ∀ i, 0 < (P.disc i).r) {i : Fin n} {q q' : Node n} (hq : q ≠ .inr i) (hq' : q' ≠ .inr i)
    {p : ℝ × ℝ} (h : P.gauge (.inr i) p + P.gauge q p = 0) (h' : P.gauge (.inr i) p + P.gauge q' p = 0)
    (hpi : 0 < P.cdist i p) : q = q' := by
  obtain ⟨a1, a2, a⟩ := gauge_dir hq h hpi
  obtain ⟨b1, b2, b⟩ := gauge_dir hq' h' hpi
  refine dir_unique hr a b (mul_left_cancel₀ hpi.ne' ?_) (mul_left_cancel₀ hpi.ne' ?_)
  · linear_combination (-P.dirLen i q') * a1 + P.dirLen i q * b1
  · linear_combination (-P.dirLen i q') * a2 + P.dirLen i q * b2

/-- **Contact curves do not cross.** At a point `p` that is no centre, the gauges of two different pairs `{i, q}` and
`{j, q'}` do not both add up to `0`. -/
theorem gauge_cross (hr : ∀ i, 0 < (P.disc i).r) {i j : Fin n} {q q' : Node n} (hq : q ≠ .inr i) (hq' : q' ≠ .inr j)
    {p : ℝ × ℝ} (hi : 0 < P.cdist i p) (hj : 0 < P.cdist j p) (hk : ∀ k, q = .inr k → 0 < P.cdist k p)
    (h : P.gauge (.inr i) p + P.gauge q p = 0) (h' : P.gauge (.inr j) p + P.gauge q' p = 0) :
    (i = j ∧ q = q') ∨ (q = .inr j ∧ q' = .inr i) := by
  by_cases hij : i = j
  · subst hij; exact Or.inl ⟨rfl, gauge_unique hr hq hq' h h' hi⟩
  by_cases h1 : q = .inr j
  · subst h1
    exact Or.inr ⟨rfl, gauge_unique hr hq' (fun h => hij (Sum.inr_injective h)) h' (by linarith) hj⟩
  by_cases h2 : q' = .inr i
  · subst h2
    exact absurd (gauge_unique hr hq (fun h => hij (Sum.inr_injective h).symm) h (by linarith) hi) h1
  -- pair `i` with `q'` and `j` with `q`
  have s1 := P.gauge_add_nonneg h2 p
  have s2 := P.gauge_add_nonneg h1 p
  have e1 : P.gauge (.inr i) p + P.gauge q' p = 0 := by linarith
  have hqq := gauge_unique hr hq h2 h e1 hi
  subst hqq
  -- two discs in the same direction from the common node
  exfalso
  rcases q with s | k
  · obtain ⟨a1, a2, -⟩ := gauge_dir hq h hi
    obtain ⟨b1, b2, -⟩ := gauge_dir h1 h' hj
    simp only [dirLen, dirVec, one_mul] at a1 a2 b1 b2
    have hu := normal_sq T s
    have hno := P.noOverlap hij
    simp only [Disc.NoOverlap] at hno
    simp only [gauge] at h h'
    have e2 : ((P.disc i).x - (P.disc j).x) ^ 2 + ((P.disc i).y - (P.disc j).y) ^ 2
        = ((P.disc i).r - (P.disc j).r) ^ 2 := by
      have c1 : (P.disc i).x - (P.disc j).x = (P.cdist j p - P.cdist i p) * (T.normal s).1 := by
        linear_combination b1 - a1
      have c2 : (P.disc i).y - (P.disc j).y = (P.cdist j p - P.cdist i p) * (T.normal s).2 := by
        linear_combination b2 - a2
      have c3 : P.cdist j p - P.cdist i p = (P.disc j).r - (P.disc i).r := by linarith
      rw [c1, c2, c3]
      linear_combination ((P.disc j).r - (P.disc i).r) ^ 2 * hu
    rw [e2] at hno
    nlinarith [mul_pos (hr i) (hr j)]
  · have hki : (Sum.inr i : Node n) ≠ .inr k := fun e => hq e.symm
    have hkj : (Sum.inr j : Node n) ≠ .inr k := fun e => h1 e.symm
    exact hij (Sum.inr_injective (gauge_unique hr hki hkj (by linarith) (by linarith) (hk k rfl)))

end Packing

end Malfatti
