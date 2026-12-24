import Modules.Cores.TableSound
import Modules.Cores.Normal

/-!
# The three regions in the frame of the checker

For each region there is a view (the discs of the checker as discs of the plane) and a model (the radii of the gasket discs). With them `Check.checkCore_sound` gives `LosesT`, `LosesC`, `LosesG` for all shapes.
-/

namespace Malfatti

namespace Cores

namespace Check

open LVec Triangle TriGap

/-- A number `< 3` as a corner. -/
def fin (i : ℕ) : Fin 3 := Fin.ofNat 3 i

lemma fin_inj {i j : ℕ} (hi : i < 3) (hj : j < 3) (h : fin i = fin j) : i = j := by
  have := congrArg Fin.val h
  simpa [fin, Fin.ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this

lemma fin_list_inj : ∀ {p q : List ℕ}, (∀ x ∈ p, x < 3) → (∀ x ∈ q, x < 3) → p.map fin = q.map fin → p = q
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: p, b :: q, hp, hq, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [fin_inj (hp a (by simp)) (hq b (by simp)) h.1, fin_list_inj (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])) h.2]

/-- The curvature below a gap, computed as in the table. -/
lemma below_walkR : ∀ (p : List ℕ) (G : TriGap), (∀ x ∈ p, x < 3) → (G.below (p.map fin)).child 2 = walkR (G.v 0 2) (G.v 1 2) (G.v 2 2) (G.o 2) p
  | [], G, _ => by simp only [List.map_nil, below_nil, child, walkR, Pi.add_apply]; ring
  | i :: p, G, h => by
    have ih := below_walkR p (G.sub (fin i)) fun x hx => h x (by simp [hx])
    rw [List.map_cons, below_cons, ih]
    have hc : G.child 2 = G.v 0 2 + G.v 1 2 + G.v 2 2 + (G.o 2 + G.o 2) := by simp only [child, Pi.add_apply]; ring
    have hi := h i (by simp)
    match i, hi with
    | 0, _ => show walkR ((G.sub 0).v 0 2) ((G.sub 0).v 1 2) ((G.sub 0).v 2 2) ((G.sub 0).o 2) p = _
              rw [sub_v_self, sub_v_of_ne _ (by decide), sub_v_of_ne _ (by decide), hc]; rfl
    | 1, _ => show walkR ((G.sub 1).v 0 2) ((G.sub 1).v 1 2) ((G.sub 1).v 2 2) ((G.sub 1).o 2) p = _
              rw [sub_v_self, sub_v_of_ne _ (by decide), sub_v_of_ne _ (by decide), hc]; rfl
    | 2, _ => show walkR ((G.sub 2).v 0 2) ((G.sub 2).v 1 2) ((G.sub 2).v 2 2) ((G.sub 2).o 2) p = _
              rw [sub_v_self, sub_v_of_ne _ (by decide), sub_v_of_ne _ (by decide), hc]; rfl

/-! ### Labels -/

/-- The label of a gasket disc of a triangle. -/
def toLabel : Label → GasketLabel
  | .incircle => .incircle
  | .chain i j => .chain (fin i) j
  | .gap i b j p => .gap (fin i) b j (p.map fin)

lemma toLabel_inj {a b : Label} (ha : Good .triangle a) (hb : Good .triangle b) (h : toLabel a = toLabel b) : a = b := by
  match a, b with
  | .incircle, .incircle => rfl
  | .incircle, .chain _ _ => simp [toLabel] at h
  | .incircle, .gap _ _ _ _ => simp [toLabel] at h
  | .chain _ _, .incircle => simp [toLabel] at h
  | .chain _ _, .gap _ _ _ _ => simp [toLabel] at h
  | .gap _ _ _ _, .incircle => simp [toLabel] at h
  | .gap _ _ _ _, .chain _ _ => simp [toLabel] at h
  | .chain i j, .chain k l =>
    simp only [toLabel, GasketLabel.chain.injEq] at h
    rw [fin_inj ha hb h.1, h.2]
  | .gap i b j p, .gap k c l q =>
    simp only [toLabel, GasketLabel.gap.injEq] at h
    rw [fin_inj ha.1 hb.1 h.1, h.2.1, h.2.2.1, fin_list_inj ha.2 hb.2 h.2.2.2]

lemma corner_good {a : Label} (h : Good .corner a) : Good .triangle a := by
  match a, h with
  | .chain i j, h => show i < 3; have : i = 0 := h; omega
  | .gap i b j p, h => exact ⟨by have := h.1; omega, h.2⟩

lemma nodup_map_of_good {α : Type} {f : Label → α} {G : Label → Prop} (hf : ∀ a b, G a → G b → f a = f b → a = b) {l : List Label} (hl : l.Nodup) (hG : ∀ a ∈ l, G a) : (l.map f).Nodup :=
  (List.nodup_map_iff_inj_on hl).2 fun a ha b hb h => hf a b (hG a ha) (hG b hb) h

lemma gap_radius (T : Triangle) (i : Fin 3) (b : Bool) (j : ℕ) {p : List ℕ} (hp : ∀ x ∈ p, x < 3) :
    1 / (GasketLabel.disc T (.gap i b j (p.map fin))).r = walkR 0 ((1 / T.t i) ^ (2 * j)) ((1 / T.t i) ^ (2 * j + 2)) ((1 / T.t i) ^ (2 * j + 1)) p := by
  obtain ⟨h0, h1, h2, h3⟩ := rootGap_curv T i b j
  show 1 / (1 / _) = _
  rw [one_div_one_div, below_walkR p _ hp, h0, h1, h2, h3]
  have e1 : (1 / T.t i) ^ (2 * j) = 1 / T.t i ^ (2 * j) := by rw [div_pow, one_pow]
  have e2 : (1 / T.t i) ^ (2 * j + 2) = 1 / T.t i ^ (2 * (j + 1)) := by rw [div_pow, one_pow]; rfl
  have e3 : (1 / T.t i) ^ (2 * j + 1) = 1 / (T.t i * T.t i ^ (2 * j)) := by rw [div_pow, one_pow, pow_succ, mul_comm]
  rw [e1, e2, e3]

/-- Curvatures scale. -/
lemma walkR_smul (c : ℝ) : ∀ (p : List ℕ) (a b d o : ℝ), walkR (c * a) (c * b) (c * d) (c * o) p = c * walkR a b d o p
  | [], a, b, d, o => by simp only [walkR]; ring
  | 0 :: p, a, b, d, o => by
    have := walkR_smul c p (a + b + d + (o + o)) b d (o + b + d)
    simp only [walkR]; rw [← this]; congr 1 <;> ring
  | 1 :: p, a, b, d, o => by
    have := walkR_smul c p a (a + b + d + (o + o)) d (o + d + a)
    simp only [walkR]; rw [← this]; congr 1 <;> ring
  | (_ + 2) :: p, a, b, d, o => by
    have := walkR_smul c p a b (a + b + d + (o + o)) (o + a + b)
    simp only [walkR]; rw [← this]; congr 1 <;> ring

/-! ### The whole triangle -/

/-- `tan (Xᵢ / 2)`. -/
noncomputable def tanHalf (T : Triangle) (i : Fin 3) : ℝ := (1 - T.t i ^ 2) / (2 * T.t i)

lemma tanHalf_eq (T : Triangle) (i : Fin 3) : 1 - T.t i ^ 2 = 2 * T.t i * tanHalf T i := by
  have := T.pos i; unfold tanHalf; field_simp

lemma tanHalf_pos (T : Triangle) (i : Fin 3) : 0 < tanHalf T i := div_pos (T.one_sub_sq_pos i) (mul_pos two_pos (T.pos i))

/-- The angles add up to `π`. -/
lemma tanHalf_sum (T : Triangle) : tanHalf T 0 * tanHalf T 1 + tanHalf T 1 * tanHalf T 2 + tanHalf T 2 * tanHalf T 0 = 1 := by
  have h0 := T.pos 0
  have h1 := T.pos 1
  have h2 := T.pos 2
  have h := T.angle_sum
  unfold tanHalf
  field_simp
  linear_combination (T.t 0 * T.t 1 * T.t 2 - (T.t 0 + T.t 1 + T.t 2)) * h

lemma tanHalf_anti (T : Triangle) {i j : Fin 3} (h : T.t i ≤ T.t j) : tanHalf T j ≤ tanHalf T i := by
  have hi := T.pos i
  have hj := T.pos j
  unfold tanHalf
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by positivity : 0 ≤ 1 + T.t i * T.t j)]

lemma cos4_tanHalf (T : Triangle) (i : Fin 3) : (1 + tanHalf T i ^ 2) * cos4 (T.t i) = tanHalf T i ^ 2 - 1 := by
  have h := T.pos i; unfold tanHalf cos4; field_simp; ring

lemma sin4_tanHalf (T : Triangle) (i : Fin 3) : (1 + tanHalf T i ^ 2) * sin4 (T.t i) = 2 * tanHalf T i := by
  have h := T.pos i; unfold tanHalf sin4; field_simp; ring

lemma triangle_shape (T : Triangle) (h02 : T.t 0 ≤ T.t 2) (h21 : T.t 2 ≤ T.t 1) : Shape .triangle (tanHalf T 1) (tanHalf T 2) := by
  have h1 := tanHalf_pos T 1
  have h2 := tanHalf_anti T h21
  have h3 := tanHalf_anti T h02
  have h4 := tanHalf_sum T
  exact ⟨h1, h2, by nlinarith⟩

lemma triangle_model (T : Triangle) (h02 : T.t 0 ≤ T.t 2) (h21 : T.t 2 ≤ T.t 1) :
    Model .triangle (tanHalf T 1) (tanHalf T 2) (fun g => ∃ l : List GasketLabel, l.Nodup ∧ g = l.map fun a => (a.disc T).r) (fun a => ((toLabel a).disc T).r) (fun i => T.t (fin i)) where
  shape := triangle_shape T h02 h21
  list l hl hG := ⟨l.map toLabel, nodup_map_of_good (fun _ _ => toLabel_inj) hl hG, by rw [List.map_map]; rfl⟩
  pos a _ := GasketLabel.disc_r_pos T _
  curv a ha := by
    match a, ha with
    | .incircle, _ => show 1 / (1 : ℝ) = 1; norm_num
    | .chain i j, _ => rfl
    | .gap i b j p, ha => exact gap_radius T (fin i) b j ha.2
  t_pos _ i _ := T.pos _
  triangle _ i hi := by
    match i, hi with
    | 0, _ =>
      have h : half (tanHalf T 1) (tanHalf T 2) 0 = tanHalf T 0 := by
        have h1 := tanHalf_pos T 1
        have h2 := tanHalf_pos T 2
        have h4 := tanHalf_sum T
        show (1 - tanHalf T 1 * tanHalf T 2) / (tanHalf T 1 + tanHalf T 2) = _
        rw [div_eq_iff (by positivity)]; linarith
      rw [h]; exact tanHalf_eq T 0
    | 1, _ => exact tanHalf_eq T 1
    | 2, _ => exact tanHalf_eq T 2
  corner h := by simp at h

lemma triangle_view (T : Triangle) : View .triangle (tanHalf T 1) (tanHalf T 2) (fun k => LVec.ofSide (T.normal k) 1) (fun x y r => ⟨1 - y, x, r⟩) where
  radius _ _ _ := rfl
  overlap x y r x' y' r' h := by show (1 - y - (1 - y')) ^ 2 + (x - x') ^ 2 ≤ _; linarith
  curv i := by simp [LVec.ofSide]
  gap h := by simp at h
  reach node hn x y r h := by
    match node, hn with
    | 0, _ =>
      have h : y ≤ r := h
      show -r ≤ _
      simp [LVec.ofSide, Triangle.normal]; linarith
    | 1, _ =>
      have h : tanHalf T 2 ^ 2 * (y - r) - 2 * tanHalf T 2 * x - (r + y - 2) ≤ 0 := h
      have hc := cos4_tanHalf T 2
      have hs := sin4_tanHalf T 2
      have h0 : 0 < 1 + tanHalf T 2 ^ 2 := by positivity
      show -r ≤ cos4 (T.t 2) * (1 - y) + sin4 (T.t 2) * x - (0 * ((1 - y) ^ 2 + x ^ 2 - r ^ 2) + 2 * 1) / 2
      have key : 0 ≤ (1 + tanHalf T 2 ^ 2) * (cos4 (T.t 2) * (1 - y) + sin4 (T.t 2) * x - 1 + r) := by
        have : (1 + tanHalf T 2 ^ 2) * (cos4 (T.t 2) * (1 - y) + sin4 (T.t 2) * x - 1 + r)
            = ((1 + tanHalf T 2 ^ 2) * cos4 (T.t 2)) * (1 - y) + ((1 + tanHalf T 2 ^ 2) * sin4 (T.t 2)) * x + (1 + tanHalf T 2 ^ 2) * (r - 1) := by ring
        rw [this, hc, hs]; linarith
      have := nonneg_of_mul_nonneg_right key h0
      linarith
    | 2, _ =>
      have h : tanHalf T 1 ^ 2 * (y - r) + 2 * tanHalf T 1 * x - (r + y - 2) ≤ 0 := h
      have hc := cos4_tanHalf T 1
      have hs := sin4_tanHalf T 1
      have h0 : 0 < 1 + tanHalf T 1 ^ 2 := by positivity
      show -r ≤ cos4 (T.t 1) * (1 - y) + -sin4 (T.t 1) * x - (0 * ((1 - y) ^ 2 + x ^ 2 - r ^ 2) + 2 * 1) / 2
      have key : 0 ≤ (1 + tanHalf T 1 ^ 2) * (cos4 (T.t 1) * (1 - y) + -sin4 (T.t 1) * x - 1 + r) := by
        have : (1 + tanHalf T 1 ^ 2) * (cos4 (T.t 1) * (1 - y) + -sin4 (T.t 1) * x - 1 + r)
            = ((1 + tanHalf T 1 ^ 2) * cos4 (T.t 1)) * (1 - y) - ((1 + tanHalf T 1 ^ 2) * sin4 (T.t 1)) * x + (1 + tanHalf T 1 ^ 2) * (r - 1) := by ring
        rw [this, hc, hs]; linarith
      have := nonneg_of_mul_nonneg_right key h0
      linarith

/-! ### A corner -/

lemma corner_model (T : Triangle) : Model .corner (T.t 0) (T.t 0) (fun g => ∃ l : List GasketLabel, l.Nodup ∧ (∀ a ∈ l, InCorner 0 a) ∧ g = l.map fun a => (a.disc T).r / T.t 0 ^ 2)
    (fun a => ((toLabel a).disc T).r / T.t 0 ^ 2) (fun i => T.t (fin i)) where
  shape := ⟨T.pos 0, T.lt_one 0, rfl⟩
  list l hl hG := by
    refine ⟨l.map toLabel, nodup_map_of_good (fun _ _ => toLabel_inj) hl fun a ha => corner_good (hG a ha), fun a ha => ?_, by rw [List.map_map]; rfl⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have := hG b hb
    match b, this with
    | .chain i j, h => obtain rfl : i = 0 := h; rfl
    | .gap i b j p, h => obtain rfl : i = 0 := h.1; rfl
  pos a _ := div_pos (GasketLabel.disc_r_pos T _) (pow_pos (T.pos 0) 2)
  curv a ha := by
    have h0 := T.pos 0
    match a, ha with
    | .chain i j, ha =>
      obtain rfl : i = 0 := ha
      show 1 / (T.t 0 ^ (2 * (j + 1)) / T.t 0 ^ 2) = 1 / T.t 0 ^ (2 * j)
      congr 1
      rw [div_eq_iff (by positivity)]; ring
    | .gap i b j p, ha =>
      obtain ⟨rfl, hp⟩ := ha
      have h1 := gap_radius T (fin 0) b j hp
      show 1 / ((GasketLabel.disc T (.gap (fin 0) b j (p.map fin))).r / T.t 0 ^ 2) = _
      have h2 : 1 / ((GasketLabel.disc T (.gap (fin 0) b j (p.map fin))).r / T.t 0 ^ 2) = T.t 0 ^ 2 * (1 / (GasketLabel.disc T (.gap (fin 0) b j (p.map fin))).r) := by
        rw [one_div_div, mul_one_div]
      rw [h2, h1, ← walkR_smul]
      have e : T.t (fin 0) = T.t 0 := rfl
      rw [e]
      match j with
      | 0 =>
        show _ = walkR 0 (T.t 0 ^ 2) 1 (T.t 0) p
        congr 1
        · ring
        · simp
        · show T.t 0 ^ 2 * (1 / T.t 0) ^ 2 = 1; field_simp
        · show T.t 0 ^ 2 * (1 / T.t 0) ^ 1 = T.t 0; field_simp
      | j + 1 =>
        show _ = walkR 0 ((1 / T.t 0) ^ (2 * j)) ((1 / T.t 0) ^ (2 * j + 2)) ((1 / T.t 0) ^ (2 * j + 1)) p
        have f : ∀ m : ℕ, T.t 0 ^ 2 * (1 / T.t 0) ^ (m + 2) = (1 / T.t 0) ^ m := fun m => by rw [pow_add]; field_simp
        congr 1
        · ring
        · exact f (2 * j)
        · exact f (2 * j + 2)
        · exact f (2 * j + 1)
  t_pos _ i _ := T.pos _
  triangle h := by simp at h
  corner _ := rfl

lemma corner_view (t : ℝ) : View .corner t t (cornerNodes t) (fun x y r => ⟨-x, -y, r⟩) where
  radius _ _ _ := rfl
  overlap x y r x' y' r' h := by show (-x - -x') ^ 2 + (-y - -y') ^ 2 ≤ _; linarith
  curv i := by fin_cases i <;> simp [cornerNodes]; positivity
  gap h := by simp at h
  reach node hn x y r h := by
    have h0 : 0 < 1 + t ^ 2 := by positivity
    match node, hn with
    | 0, _ =>
      have h : t ^ 2 * (x ^ 2 + y ^ 2 - r ^ 2) + 2 * (y - r) ≤ 0 := h
      show -r ≤ 0 * -x + 1 * -y - (t ^ 2 * ((-x) ^ 2 + (-y) ^ 2 - r ^ 2) + 0) / 2
      linarith
    | 1, _ =>
      have h : t ^ 2 * (y - r) - 2 * t * x - (r + y - 2) ≤ 0 := h
      show -r ≤ -(2 * t) / (1 + t ^ 2) * -x + -(1 - t ^ 2) / (1 + t ^ 2) * -y - (0 * ((-x) ^ 2 + (-y) ^ 2 - r ^ 2) + 4 / (1 + t ^ 2)) / 2
      have : -(2 * t) / (1 + t ^ 2) * -x + -(1 - t ^ 2) / (1 + t ^ 2) * -y - (0 * ((-x) ^ 2 + (-y) ^ 2 - r ^ 2) + 4 / (1 + t ^ 2)) / 2 = (2 * t * x + (1 - t ^ 2) * y - 2) / (1 + t ^ 2) := by
        field_simp; ring
      rw [this, le_div_iff₀ h0]; linarith
    | 2, _ =>
      have h : t ^ 2 * (y - r) + 2 * t * x - (r + y - 2) ≤ 0 := h
      show -r ≤ 2 * t / (1 + t ^ 2) * -x + -(1 - t ^ 2) / (1 + t ^ 2) * -y - (0 * ((-x) ^ 2 + (-y) ^ 2 - r ^ 2) + 4 / (1 + t ^ 2)) / 2
      have : 2 * t / (1 + t ^ 2) * -x + -(1 - t ^ 2) / (1 + t ^ 2) * -y - (0 * ((-x) ^ 2 + (-y) ^ 2 - r ^ 2) + 4 / (1 + t ^ 2)) / 2 = (-(2 * t * x) + (1 - t ^ 2) * y - 2) / (1 + t ^ 2) := by
        field_simp; ring
      rw [this, le_div_iff₀ h0]; linarith

/-! ### A gap -/

/-- The steps to a disc in a gap. -/
def steps : Label → List (Fin 3)
  | .gap _ _ _ p => p.map fin
  | _ => []

lemma walkR_pos : ∀ (p : List ℕ) {a b c o : ℝ}, 0 ≤ a → 0 < b → 0 ≤ c → 0 < o → 0 < walkR a b c o p
  | [], a, b, c, o, ha, hb, hc, ho => by simp only [walkR]; linarith
  | 0 :: p, a, b, c, o, ha, hb, hc, ho => walkR_pos p (a := a + b + c + (o + o)) (by linarith) hb hc (by linarith)
  | 1 :: p, a, b, c, o, ha, hb, hc, ho => walkR_pos p (b := a + b + c + (o + o)) ha (by linarith) hc (by linarith)
  | (_ + 2) :: p, a, b, c, o, ha, hb, hc, ho => walkR_pos p (c := a + b + c + (o + o)) ha hb (by linarith) (by linarith)

lemma gap_model {k s : ℝ} (hs : GapShape k s) : Model .gap k s (fun g => ∃ l : List (List (Fin 3)), l.Nodup ∧ g = l.map fun p => 1 / ((gapOf k s).below p).child 2)
    (fun a => 1 / ((gapOf k s).below (steps a)).child 2) (fun _ => 1) := by
  have key : ∀ p : List ℕ, (∀ x ∈ p, x < 3) → ((gapOf k s).below (p.map fin)).child 2 = walkR k 1 ((s ^ 2 - k) / (1 + k)) s p := fun p hp => below_walkR p _ hp
  have hc : 0 ≤ (s ^ 2 - k) / (1 + k) := div_nonneg (by nlinarith [hs.1, hs.2.2.1]) (by linarith [hs.1])
  refine ⟨hs, fun l hl hG => ⟨l.map steps, nodup_map_of_good (G := Good .gap) (fun a b ha hb h => ?_) hl hG, by rw [List.map_map]; rfl⟩, fun a ha => ?_, fun a ha => ?_,
    fun h => absurd rfl h, fun h => by simp at h, fun h => by simp at h⟩
  · match a, b, ha, hb with
    | .gap i b j p, .gap i' b' j' p', ⟨h1, h2, h3, h4⟩, ⟨g1, g2, g3, g4⟩ =>
      rw [h1, h2, h3, g1, g2, g3, fin_list_inj h4 g4 h]
  · match a, ha with
    | .gap i b j p, ⟨_, _, _, hp⟩ => exact one_div_pos.2 (by rw [show steps (.gap i b j p) = p.map fin from rfl, key p hp]; exact walkR_pos p hs.1 one_pos hc hs.2.1)
  · match a, ha with
    | .gap i b j p, ⟨_, _, _, hp⟩ => show 1 / (1 / _) = _; rw [one_div_one_div]; exact key p hp

lemma gap_view {k s : ℝ} (hs : GapShape k s) : View .gap k s (gapOf k s).v (fun x y r => ⟨-x, 1 - y, r⟩) where
  radius _ _ _ := rfl
  overlap x y r x' y' r' h := by show (-x - -x') ^ 2 + (1 - y - (1 - y')) ^ 2 ≤ _; linarith
  curv i := by
    have h0 := hs.1
    have h1 : 0 ≤ (s ^ 2 - k) / (1 + k) := div_nonneg (by nlinarith [hs.1, hs.2.2.1]) (by linarith)
    fin_cases i
    exacts [h0, zero_le_one, h1]
  gap _ := by nlinarith [hs.1, hs.2.2.1]
  reach node hn x y r h := by
    have h0 : 0 < 1 + k := by linarith [hs.1]
    match node, hn with
    | 0, _ =>
      have h : k * (x ^ 2 + y ^ 2 - r ^ 2) + 2 * (y - r) ≤ 0 := h
      show -r ≤ 0 * -x + (k + 1) * (1 - y) - (k * ((-x) ^ 2 + (1 - y) ^ 2 - r ^ 2) + (k + 2)) / 2
      linarith
    | 1, _ =>
      have h : x ^ 2 + (y - 1) ^ 2 ≤ (r + 1) ^ 2 := h
      show -r ≤ 0 * -x + 0 * (1 - y) - (1 * ((-x) ^ 2 + (1 - y) ^ 2 - r ^ 2) + -1) / 2
      linarith
    | 2, _ =>
      have h : (s ^ 2 - k) * (x ^ 2 + y ^ 2 - r ^ 2) + 2 * k * (y - r) + 4 * s * x - 2 * (r + y - 2) ≤ 0 := h
      show -r ≤ 2 * s / (1 + k) * -x + (s ^ 2 - 1) / (1 + k) * (1 - y) - ((s ^ 2 - k) / (1 + k) * ((-x) ^ 2 + (1 - y) ^ 2 - r ^ 2) + ((s ^ 2 - k) / (1 + k) + 2)) / 2
      have : 2 * s / (1 + k) * -x + (s ^ 2 - 1) / (1 + k) * (1 - y) - ((s ^ 2 - k) / (1 + k) * ((-x) ^ 2 + (1 - y) ^ 2 - r ^ 2) + ((s ^ 2 - k) / (1 + k) + 2)) / 2
          = (-(2 * s * x) + (s ^ 2 - 1) * (1 - y) - ((s ^ 2 - k) * (x ^ 2 + (1 - y) ^ 2 - r ^ 2) + (s ^ 2 - k) + 2 * (1 + k)) / 2) / (1 + k) := by field_simp; ring
      rw [this, le_div_iff₀ h0]; linarith

end Check

end Cores

end Malfatti
