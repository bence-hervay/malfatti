import Modules.General.Triangulation
import Modules.Euclidean.Trig

/-!
# The equations of an optimal packing

`Model n φ r` lists everything the certificates use about an optimal packing of `n` discs with positive radii `r` in the
triangle with angles `π - 4 φ_X`: its faces form a triangulation (`Face`, `Adj`), and the radii satisfy

* `angles`: the half-angles of the faces around a disc add up to `π`;
* `step`, `first`, `last`: positions of the touching points along each side.

Coordinates no longer occur. `Packing.Optimal.exists_model` constructs the model, `Model.rot` and `Model.mirror` rename
the three sides, so that one may assume `φ 0 ≥ φ 1 ≥ φ 2`.
-/

namespace Malfatti

open Triangle Variational Real

variable {n : ℕ}

/-- The corner opposite to the third side: sides `s` and `s'` meet at corner `third s s'`. -/
def third (s s' : Fin 3) : Fin 3 := -(s + s')

/-- Half of the angle at the centre of disc `i` in a face with the nodes `v` and `w`. -/
noncomputable def half (φ : Fin 3 → ℝ) (r : Fin n → ℝ) (i : Fin n) : Node n → Node n → ℝ
  | .inr j, .inr k => arctan (√(r i * r j * r k / (r i + r j + r k)) / r i)
  | .inr j, .inl _ => arctan √(r j / r i)
  | .inl _, .inr j => arctan √(r j / r i)
  | .inl s, .inl s' => 2 * φ (third s s')

/-- The combinatorial structure and the equations of an optimal packing. -/
structure Model (n : ℕ) (φ : Fin 3 → ℝ) (r : Fin n → ℝ) where
  /-- The nodes `u` and `v` touch. -/
  Adj : Node n → Node n → Prop
  /-- The nodes `u`, `v`, `w` bound a face, anticlockwise. -/
  Face : Node n → Node n → Node n → Prop
  symm : ∀ {u v}, Adj u v → Adj v u
  ne : ∀ {u v}, Adj u v → u ≠ v
  cyc : ∀ {u v w}, Face u v w → Face v w u
  unique : ∀ {u v w w'}, Face u v w → Face u v w' → w = w'
  adj : ∀ {u v w}, Face u v w → Adj u v
  next : ∀ {i v}, Adj (.inr i) v → ∃ w, Face (.inr i) v w
  prev : ∀ {i v}, Adj (.inr i) v → ∃ w, Face (.inr i) w v
  side : ∀ s, ∃ w, Face (.inl s) (.inl (s + 1)) w
  outer : ∀ s w, ¬ Face (.inl (s + 1)) (.inl s) w
  connected : ∀ D : Node n → Node n → Prop, (∀ {u v}, D u v → Adj u v) → (∀ s, D (.inl s) (.inl (s + 1))) →
    (∀ {u v w}, D u v → Face u v w → D v w ∧ D w u) →
    (∀ {u v}, D u v → (∀ s, ¬ (u = .inl s ∧ v = .inl (s + 1))) → D v u) → ∀ i, ∃ v, D v (.inr i)
  card_le : ∀ S : Finset (Node n × Node n), (∀ p ∈ S, Adj p.1 p.2) → S.card ≤ 6 * n + 6
  /-- Half-angles around a disc add up to `π`. -/
  angles : ∀ (i : Fin n) (S : Finset (Node n × Node n)), S.Nonempty → (∀ p ∈ S, Face (.inr i) p.1 p.2) →
    (∀ p ∈ S, ∃ q ∈ S, q.1 = p.2) → (∀ p ∈ S, ∃ q ∈ S, q.2 = p.1) → ∑ p ∈ S, half φ r i p.1 p.2 = π
  /-- `pos s i`: position of the centre of disc `i` along side `s`, from the corner with side `s + 1` to the corner
  with side `s + 2`, measured from the touching point of the incircle. -/
  pos : Fin 3 → Fin n → ℝ
  step : ∀ {s i j}, Face (.inl s) (.inr i) (.inr j) → pos s j - pos s i = 2 * √(r i * r j)
  first : ∀ {s i}, Face (.inl s) (.inl (s + 1)) (.inr i) → pos s i = -((1 - r i) * tan (2 * φ (s + 2)))
  last : ∀ {s i}, Face (.inl s) (.inr i) (.inl (s + 2)) → pos s i = (1 - r i) * tan (2 * φ (s + 1))

/-! ### Half-angles -/

lemma arccos_eq_two_arctan {x c : ℝ} (hx : 0 ≤ x) (h : c * (1 + x ^ 2) = 1 - x ^ 2) : arccos c = 2 * arctan x := by
  have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hc : c = cos (2 * arctan x) := by
    rw [cos_two_mul, cos_sq_arctan]; field_simp; linarith
  rw [hc, arccos_cos]
  · have := arctan_nonneg.2 hx; linarith
  · have := arctan_lt_pi_div_two x; linarith

namespace Triangle

variable (T : Triangle)

/-- The angles `φ_X = (π - X) / 4` of a shape. -/
noncomputable def phi (i : Fin 3) : ℝ := arctan (T.t i)

lemma phi_pos (i : Fin 3) : 0 < T.phi i := arctan_pos.2 (T.pos i)
lemma phi_lt (i : Fin 3) : T.phi i < π / 4 := by
  rw [← arctan_one]; exact arctan_strictMono (T.lt_one i)
lemma tan_phi (i : Fin 3) : tan (T.phi i) = T.t i := tan_arctan _
lemma cos_phi (i : Fin 3) : cos (T.phi i) ≠ 0 := (cos_arctan_pos _).ne'

lemma cos4_phi (i : Fin 3) : cos4 (T.t i) = cos (4 * T.phi i) := by
  rw [← T.tan_phi i, Statement.cos4_tan (T.cos_phi i)]
lemma sin4_phi (i : Fin 3) : sin4 (T.t i) = sin (4 * T.phi i) := by
  rw [← T.tan_phi i, Statement.sin4_tan (T.cos_phi i)]

/-- `(1 - cos 4φ) / sin 4φ = tan 2φ`. -/
lemma tan_two_phi (i : Fin 3) : tan (2 * T.phi i) * sin4 (T.t i) = 1 - cos4 (T.t i) := by
  have h0 := T.phi_pos i
  have h1 := T.phi_lt i
  have hc : cos (2 * T.phi i) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
  rw [cos4_phi, sin4_phi, show 4 * T.phi i = 2 * (2 * T.phi i) by ring, sin_two_mul (2 * T.phi i),
    cos_two_mul (2 * T.phi i), tan_eq_sin_div_cos]
  field_simp
  linear_combination 2 * sin_sq_add_cos_sq (2 * T.phi i)

end Triangle

namespace Packing

variable {T : Triangle} {P : Packing T n}

/-- The angles of the faces are twice the half-angles. -/
lemma ang_eq_two_half (hr : ∀ i, 0 < (P.disc i).r) {i : Fin n} {v w : Node n} (h1 : P.Adj (.inr i) v)
    (h2 : P.Adj v w) (h3 : P.Adj w (.inr i)) :
    P.ang i v w = 2 * half T.phi (fun i => (P.disc i).r) i v w := by
  have ri := hr i
  -- a disc `j` and a side `s`
  have key : ∀ {j s}, P.Adj (.inr i) (.inr j) → TouchesSide T (P.disc i) s → TouchesSide T (P.disc j) s →
      arccos (dot (P.dirVec i (.inr j)) (P.dirVec i (.inl s)) / (P.dirLen i (.inr j) * P.dirLen i (.inl s)))
        = 2 * arctan √((P.disc j).r / (P.disc i).r) := by
    intro j s _ hi hj
    have rj := hr j
    apply arccos_eq_two_arctan (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    unfold TouchesSide at hi hj
    simp only [dot, dirVec, dirLen, Disc.centre] at *
    field_simp
    linear_combination hj - hi
  rcases v with s | j <;> rcases w with s' | k
  · -- two sides
    have h0 := T.phi_pos (third s s')
    have h4 := T.phi_lt (third s s')
    have hd : dot (T.normal s) (T.normal s') = cos4 (T.t (third s s')) := by
      rcases fin3_ne_cases h2 with rfl | rfl
      · rw [dot_normal_succ, show ∀ m : Fin 3, third m (m + 1) = m + 2 by decide]
      · rw [dot_comm, dot_normal_succ, show ∀ m : Fin 3, third (m + 1) m = m + 2 by decide]
    show arccos (dot (T.normal s) (T.normal s') / (1 * 1)) = 2 * (2 * T.phi (third s s'))
    rw [mul_one, div_one, hd, cos4_phi, arccos_cos (by linarith) (by linarith)]
    ring
  · -- a side and a disc
    rw [ang, dot_comm, mul_comm (P.dirLen i _)]
    exact key h3.symm h1 h2.symm
  · exact key h1 h3 h2
  · -- two discs
    have rj := hr j
    have rk := hr k
    have e1 := h1.2
    have e2 := h2.2
    have e3 := h3.2
    unfold Touches at e1 e2 e3
    refine arccos_eq_two_arctan (by positivity) ?_
    rw [div_pow, Real.sq_sqrt (by positivity)]
    simp only [dot, dirVec, dirLen]
    field_simp
    linear_combination ((P.disc i).r * ((P.disc i).r + (P.disc j).r + (P.disc k).r) + (P.disc j).r * (P.disc k).r)
      * (e2 - e1 - e3) / 2

/-- Position of the centre of disc `i` along side `s`. -/
noncomputable def sidePos (P : Packing T n) (s : Fin 3) (i : Fin n) : ℝ := cross (P.disc i).centre (T.normal s)

lemma sidePos_step (hr : ∀ i, 0 < (P.disc i).r) {s : Fin 3} {i j : Fin n} (hi : TouchesSide T (P.disc i) s)
    (hj : TouchesSide T (P.disc j) s) (hij : Touches (P.disc i) (P.disc j))
    (hturn : 0 < cross (P.dirVec i (.inr j)) (P.dirVec i (.inl s))) :
    P.sidePos s j - P.sidePos s i = 2 * √((P.disc i).r * (P.disc j).r) := by
  have ri := hr i
  have rj := hr j
  have hn := normal_sq T s
  unfold TouchesSide at hi hj
  unfold Touches at hij
  have e : P.sidePos s j - P.sidePos s i = cross (P.dirVec i (.inr j)) (P.dirVec i (.inl s)) := by
    simp only [sidePos, cross, dirVec, Disc.centre]; ring
  rw [e]
  set c := cross (P.dirVec i (.inr j)) (P.dirVec i (.inl s)) with hc
  have hsq : c ^ 2 = (2 * √((P.disc i).r * (P.disc j).r)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hc]
    simp only [cross, dirVec, dot, Disc.centre] at *
    set a := (T.normal s).1
    set b := (T.normal s).2
    set x := (P.disc j).x - (P.disc i).x with hx
    set y := (P.disc j).y - (P.disc i).y with hy
    have h1 : a * x + b * y = (P.disc i).r - (P.disc j).r := by rw [hx, hy]; linear_combination hj - hi
    have h2 : x ^ 2 + y ^ 2 = ((P.disc i).r + (P.disc j).r) ^ 2 := by rw [hx, hy]; linear_combination -hij
    linear_combination (x ^ 2 + y ^ 2) * hn + h2 - (a * x + b * y + (P.disc i).r - (P.disc j).r) * h1
  exact (pow_left_inj₀ hturn.le (by positivity) two_ne_zero).1 hsq

lemma sidePos_first {s : Fin 3} {i : Fin n} (h1 : TouchesSide T (P.disc i) s) (h2 : TouchesSide T (P.disc i) (s + 1)) :
    P.sidePos s i = -((1 - (P.disc i).r) * tan (2 * T.phi (s + 2))) := by
  have hs := sin4_pos (T.pos (s + 2)) (T.lt_one (s + 2))
  have ht := T.tan_two_phi (s + 2)
  have hn := normal_sq T s
  have hd := T.dot_normal_succ s
  have hc := T.cross_normal_succ s
  apply mul_right_cancel₀ hs.ne'
  unfold TouchesSide at h1 h2
  simp only [sidePos, cross, dot, Disc.centre] at *
  rw [← hc] at ht ⊢
  rw [← hd] at ht
  linear_combination (1 - (P.disc i).r) * ht
    + ((T.normal s).1 * (T.normal (s + 1)).1 + (T.normal s).2 * (T.normal (s + 1)).2) * h1
    - ((T.normal s).1 ^ 2 + (T.normal s).2 ^ 2) * h2 - (1 - (P.disc i).r) * hn

lemma sidePos_last {s : Fin 3} {i : Fin n} (h1 : TouchesSide T (P.disc i) s) (h2 : TouchesSide T (P.disc i) (s + 2)) :
    P.sidePos s i = (1 - (P.disc i).r) * tan (2 * T.phi (s + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : Fin 3, s = m + 1 := ⟨s + 2, by rw [fin3_add_two_add_one]⟩
  rw [fin3_add_one_add_one]
  rw [fin3_add_one_add_two] at h2
  have hs := sin4_pos (T.pos (m + 2)) (T.lt_one (m + 2))
  have ht := T.tan_two_phi (m + 2)
  have hn := normal_sq T (m + 1)
  have hd := T.dot_normal_succ m
  have hc := T.cross_normal_succ m
  apply mul_right_cancel₀ hs.ne'
  unfold TouchesSide at h1 h2
  simp only [sidePos, cross, dot, Disc.centre] at *
  rw [← hc] at ht ⊢
  rw [← hd] at ht
  linear_combination -(1 - (P.disc i).r) * ht
    - ((T.normal m).1 * (T.normal (m + 1)).1 + (T.normal m).2 * (T.normal (m + 1)).2) * h1
    + ((T.normal (m + 1)).1 ^ 2 + (T.normal (m + 1)).2 ^ 2) * h2 + (1 - (P.disc i).r) * hn

/-- **An optimal packing with positive radii satisfies the equations.** -/
theorem Optimal.exists_model (hP : P.Optimal) (hr : ∀ i, 0 < (P.disc i).r) :
    ∃ M : Model n T.phi (fun i => (P.disc i).r), ∀ u v, M.Adj u v → P.Adj u v := by
  obtain ⟨F⟩ := exists_triangulation hP hr
  have a2 : ∀ {u v w}, F.Face u v w → P.Adj v w := fun h => F.adj (F.cyc h)
  have a3 : ∀ {u v w}, F.Face u v w → P.Adj w u := fun h => F.adj (F.cyc (F.cyc h))
  exact ⟨{
    Adj := P.Adj
    Face := F.Face
    symm := Adj.symm
    ne := Adj.ne
    cyc := F.cyc
    unique := F.unique
    adj := F.adj
    next := F.next
    prev := F.prev
    side := F.side
    outer := F.outer
    connected := F.connected
    card_le := F.card_le
    angles := fun i S h0 h1 h2 _ => by
      have h := F.angles i S h0 h1 h2
      rw [Finset.sum_congr rfl fun p hp => ang_eq_two_half hr (F.adj (h1 p hp)) (a2 (h1 p hp)) (a3 (h1 p hp)),
        ← Finset.mul_sum] at h
      linarith
    pos := P.sidePos
    step := fun h => sidePos_step hr (F.adj h) (a3 h) (a2 h).2 (F.turn (F.cyc h))
    first := fun h => sidePos_first (a3 h) (a2 h)
    last := fun h => sidePos_last (F.adj h) (a2 h) }, fun _ _ h => h⟩

end Packing

/-! ### Renaming the sides -/

lemma half_comm (φ : Fin 3 → ℝ) (r : Fin n → ℝ) (i : Fin n) (v w : Node n) : half φ r i v w = half φ r i w v := by
  rcases v with s | j <;> rcases w with s' | k
  · simp only [half, third, add_comm]
  · rfl
  · rfl
  · simp only [half]; congr 3; ring

/-- Rename the sides by `f` and keep the discs. -/
def ren (f : Fin 3 → Fin 3) : Node n → Node n
  | .inl s => .inl (f s)
  | .inr i => .inr i

lemma ren_ren {f g : Fin 3 → Fin 3} (h : ∀ s, f (g s) = s) (v : Node n) : ren f (ren g v) = v := by
  rcases v with s | i
  · simp [ren, h]
  · rfl

lemma ren_injective {f g : Fin 3 → Fin 3} (h : ∀ s, f (g s) = s) : Function.Injective (ren (n := n) g) :=
  fun v w e => by rw [← ren_ren h v, e, ren_ren h]

lemma half_ren (φ : Fin 3 → ℝ) (r : Fin n → ℝ) (i : Fin n) {f : Fin 3 → Fin 3}
    (hf : ∀ s s', s ≠ s' → third (f s) (f s') = f (third s s')) {v w : Node n} (hvw : v ≠ w) :
    half φ r i (ren f v) (ren f w) = half (fun s => φ (f s)) r i v w := by
  rcases v with s | j <;> rcases w with s' | k <;> simp only [ren, half]
  rw [hf s s' fun e => hvw (by rw [e])]

namespace Model

variable {φ : Fin 3 → ℝ} {r : Fin n → ℝ}

/-- Rotate the names of the sides. -/
def rot (M : Model n φ r) : Model n (fun s => φ (s + 1)) r where
  Adj u v := M.Adj (ren (· + 1) u) (ren (· + 1) v)
  Face u v w := M.Face (ren (· + 1) u) (ren (· + 1) v) (ren (· + 1) w)
  symm := M.symm
  ne h e := M.ne h (by rw [e])
  cyc := M.cyc
  unique h h' := ren_injective (f := (· + 2)) (by decide) (M.unique h h')
  adj := M.adj
  next h := by
    obtain ⟨w, hw⟩ := M.next h
    exact ⟨ren (· + 2) w, by rw [ren_ren (by decide)]; exact hw⟩
  prev h := by
    obtain ⟨w, hw⟩ := M.prev h
    exact ⟨ren (· + 2) w, by rw [ren_ren (by decide)]; exact hw⟩
  side s := by
    obtain ⟨w, hw⟩ := M.side (s + 1)
    exact ⟨ren (· + 2) w, by rw [ren_ren (by decide)]; exact hw⟩
  outer s w := M.outer (s + 1) _
  connected D h0 h1 h2 h3 i := by
    have e : ∀ v : Node n, ren (· + 1) (ren (· + 2) v) = v := ren_ren (by decide)
    have e' : ∀ v : Node n, ren (· + 2) (ren (· + 1) v) = v := ren_ren (by decide)
    obtain ⟨v, hv⟩ := M.connected (fun u v => D (ren (· + 2) u) (ren (· + 2) v))
      (fun h => by have := h0 h; rwa [e, e] at this)
      (fun s => by have := h1 (s + 2); simpa [ren, add_right_comm] using this)
      (fun h hF => h2 h (by rwa [e, e, e]))
      (fun {u v} h hs => h3 h fun s ⟨a, b⟩ => hs (s + 1) ⟨by rw [← e u, a]; rfl, by rw [← e v, b]; rfl⟩) i
    exact ⟨_, hv⟩
  card_le S hS := by
    have h := M.card_le (S.image fun p => (ren (· + 1) p.1, ren (· + 1) p.2)) (by
      intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp; exact hS q hq)
    have hi := ren_injective (n := n) (f := (· + 2)) (g := (· + 1)) (by decide)
    rwa [Finset.card_image_of_injective _ fun p q e =>
      Prod.ext (hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))] at h
  angles i S h0 h1 h2 h3 := by
    have hi := ren_injective (n := n) (f := (· + 2)) (g := (· + 1)) (by decide)
    have h := M.angles i (S.image fun p => (ren (· + 1) p.1, ren (· + 1) p.2)) (h0.image _)
      (by intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp; exact h1 q hq)
      (by
        intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨q', hq', e⟩ := h2 q hq
        exact ⟨_, Finset.mem_image_of_mem _ hq', by simp only [e]⟩)
      (by
        intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨q', hq', e⟩ := h3 q hq
        exact ⟨_, Finset.mem_image_of_mem _ hq', by simp only [e]⟩)
    rw [Finset.sum_image fun p _ q _ e => Prod.ext (hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))] at h
    rw [← h]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine (half_ren φ r i (by decide) fun e => ?_).symm
    exact M.ne (M.adj (M.cyc (h1 p hp))) (by rw [e])
  pos s i := M.pos (s + 1) i
  step := M.step
  first {s i} h := by have := M.first (s := s + 1) h; rwa [add_right_comm] at this
  last {s i} h := M.last (s := s + 1) (by rw [add_right_comm]; exact h)

lemma neg_a (s : Fin 3) : -(s + 1) + 1 = -s := by revert s; decide
lemma neg_b (s : Fin 3) : -s + 2 = -(s + 1) := by revert s; decide
lemma neg_c (s : Fin 3) : -s + 1 = -(s + 2) := by revert s; decide

/-- Reflect: exchange the names of the sides `1` and `2`; the orientation of the faces is reversed. -/
def mirror (M : Model n φ r) : Model n (fun s => φ (-s)) r where
  Adj u v := M.Adj (ren (- ·) u) (ren (- ·) v)
  Face u v w := M.Face (ren (- ·) u) (ren (- ·) w) (ren (- ·) v)
  symm := M.symm
  ne h e := M.ne h (by rw [e])
  cyc h := M.cyc (M.cyc h)
  unique h h' := ren_injective (f := (- ·)) (by decide) (M.unique (M.cyc (M.cyc h)) (M.cyc (M.cyc h')))
  adj h := M.symm (M.adj (M.cyc (M.cyc h)))
  next h := by
    obtain ⟨w, hw⟩ := M.prev h
    exact ⟨ren (- ·) w, by rw [ren_ren (by decide)]; exact hw⟩
  prev h := by
    obtain ⟨w, hw⟩ := M.next h
    exact ⟨ren (- ·) w, by rw [ren_ren (by decide)]; exact hw⟩
  side s := by
    obtain ⟨w, hw⟩ := M.side (-(s + 1))
    refine ⟨ren (- ·) w, ?_⟩
    rw [ren_ren (by decide)]
    have := M.cyc hw
    rwa [neg_a] at this
  outer s w h := by
    refine M.outer (-(s + 1)) (ren (- ·) w) ?_
    rw [neg_a]
    exact M.cyc (M.cyc h)
  connected D h0 h1 h2 h3 i := by
    have e : ∀ v : Node n, ren (- ·) (ren (- ·) v) = v := ren_ren (by decide)
    obtain ⟨v, hv⟩ := M.connected (fun u v => D (ren (- ·) v) (ren (- ·) u))
      (fun h => by have := h0 h; rw [e, e] at this; exact M.symm this)
      (fun s => by
        have := h1 (-(s + 1))
        rwa [neg_a] at this)
      (fun {u v w} h hF => by
        have := h2 (w := ren (- ·) w) h (by rw [e, e, e]; exact M.cyc hF)
        exact ⟨this.2, this.1⟩)
      (fun {u v} h hs => h3 h fun s ⟨a, b⟩ => hs (-(s + 1))
        ⟨by rw [← e u, b]; rfl, by rw [← e v, a, neg_a]; rfl⟩) i
    exact ⟨_, h3 hv fun s hs => by simp [ren] at hs⟩
  card_le S hS := by
    have h := M.card_le (S.image fun p => (ren (- ·) p.1, ren (- ·) p.2)) (by
      intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp; exact hS q hq)
    have hi := ren_injective (n := n) (f := (- ·)) (g := (- ·)) (by decide)
    rwa [Finset.card_image_of_injective _ fun p q e =>
      Prod.ext (hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))] at h
  angles i S h0 h1 h2 h3 := by
    have hi := ren_injective (n := n) (f := (- ·)) (g := (- ·)) (by decide)
    have h := M.angles i (S.image fun p => (ren (- ·) p.2, ren (- ·) p.1)) (h0.image _)
      (by intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp; exact h1 q hq)
      (by
        intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨q', hq', e⟩ := h3 q hq
        exact ⟨_, Finset.mem_image_of_mem _ hq', by simp only [e]⟩)
      (by
        intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨q', hq', e⟩ := h2 q hq
        exact ⟨_, Finset.mem_image_of_mem _ hq', by simp only [e]⟩)
    rw [Finset.sum_image fun p _ q _ e => Prod.ext (hi (congrArg Prod.snd e)) (hi (congrArg Prod.fst e))] at h
    rw [← h]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [half_comm φ]
    refine (half_ren φ r i (by decide) fun e => ?_).symm
    exact M.ne (M.adj (M.cyc (h1 p hp))) (by rw [e])
  pos s i := -M.pos (-s) i
  step {s i j} h := by
    have := M.step (s := -s) h
    rw [mul_comm (r j)] at this; linarith
  first {s i} h := by
    have := M.last (s := -s) (i := i) (by rw [neg_b]; exact h)
    rw [neg_c] at this
    rw [this]
  last {s i} h := by
    have := M.first (s := -s) (i := i) (by rw [neg_c]; exact h)
    rw [neg_b] at this
    rw [this, neg_neg]

/-- **One may assume `φ 0 ≥ φ 1 ≥ φ 2`**, by renaming the sides. -/
theorem exists_sorted (M : Model n φ r) : ∃ σ : Equiv.Perm (Fin 3), φ (σ 1) ≤ φ (σ 0) ∧ φ (σ 2) ≤ φ (σ 1) ∧
    ∃ N : Model n (fun s => φ (σ s)) r, ∀ u v, N.Adj u v → M.Adj (ren σ u) (ren σ v) := by
  let Q (σ : Equiv.Perm (Fin 3)) : Prop :=
    ∃ N : Model n (fun s => φ (σ s)) r, ∀ u v, N.Adj u v → M.Adj (ren σ u) (ren σ v)
  have e : ∀ (f g : Fin 3 → Fin 3) (u : Node n), ren f (ren g u) = ren (fun s => f (g s)) u := by
    rintro f g (s | i) <;> rfl
  have hrot : ∀ σ, Q σ → Q ((Equiv.addRight 1).trans σ) := fun σ ⟨N, h⟩ =>
    ⟨N.rot, fun u v huv => by have := h _ _ huv; rwa [e, e] at this⟩
  have hmir : ∀ σ, Q σ → Q ((Equiv.neg _).trans σ) := fun σ ⟨N, h⟩ =>
    ⟨N.mirror, fun u v huv => by have := h _ _ huv; rwa [e, e] at this⟩
  have h0 : Q (Equiv.refl _) := ⟨M, fun u v h => by
    have : ∀ u : Node n, ren (Equiv.refl (Fin 3)) u = u := by rintro (s | i) <;> rfl
    rwa [this, this]⟩
  have h1 := hrot _ h0
  have h2 := hrot _ h1
  have a : ∀ σ, Q σ → ∀ a b c : Fin 3, σ 0 = a → σ 1 = b → σ 2 = c → φ b ≤ φ a → φ c ≤ φ b →
      ∃ σ : Equiv.Perm (Fin 3), φ (σ 1) ≤ φ (σ 0) ∧ φ (σ 2) ≤ φ (σ 1) ∧ Q σ := by
    rintro σ h _ _ _ rfl rfl rfl h3 h4; exact ⟨σ, h3, h4, h⟩
  rcases le_total (φ 1) (φ 0) with h01 | h01 <;> rcases le_total (φ 2) (φ 1) with h12 | h12 <;>
    rcases le_total (φ 2) (φ 0) with h02 | h02
  · exact a _ h0 0 1 2 (by decide) (by decide) (by decide) h01 h12
  · exact a _ h0 0 1 2 (by decide) (by decide) (by decide) h01 h12
  · exact a _ (hmir _ h0) 0 2 1 (by decide) (by decide) (by decide) h02 h12
  · exact a _ h2 2 0 1 (by decide) (by decide) (by decide) h02 h01
  · exact a _ (hmir _ h1) 1 0 2 (by decide) (by decide) (by decide) h01 h02
  · exact a _ h1 1 2 0 (by decide) (by decide) (by decide) h12 h02
  · exact a _ (hmir _ h2) 2 1 0 (by decide) (by decide) (by decide) h12 h01
  · exact a _ (hmir _ h2) 2 1 0 (by decide) (by decide) (by decide) h12 h01

end Model

end Malfatti
