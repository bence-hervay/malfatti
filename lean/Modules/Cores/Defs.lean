import Checker.Leaf
import Modules.General.GasketLabels

/-!
# Cores: the statements that the three parts of the proof share

An optimal packing is a triangulation. A disc that touches three nodes which touch each other cuts its region into three smaller ones; if this
goes on until nothing is left, the region is *stacked*, and its discs are gasket discs. If a packing is not stacked, take a smallest region
that is not. It starts with a *core*: a triangulation with `k ≥ 3` inner nodes in which every triangle is a face. The faces of the core are filled with
stacked discs. The parts of the proof are

* **combinatorics** (`Surface`, `Leaf`, `Surface.Describes`): such a core exists in every triangulation that is not stacked, and it is in a computed list;
* **geometry** (`LosesIn`): overlapping discs for the core and for its fillings (`Fill`) bound the area in the region from above, and gasket discs of the
  region can replace what is there;
* **checker**: a computation proves `LosesIn` for all shapes of the region.
-/

namespace Malfatti

namespace Cores

/-! ### Combinatorics -/

/-- A connected closed surface made of triangles, with at least the Euler characteristic of the sphere. `third u v` is the third node of the face on the left of `u → v`. -/
structure Surface (ι : Type*) [Fintype ι] where
  Adj : ι → ι → Prop
  third : ι → ι → ι
  symm : ∀ {u v}, Adj u v → Adj v u
  ne : ∀ {u v}, Adj u v → u ≠ v
  adj_third : ∀ {u v}, Adj u v → Adj v (third u v)
  third_third : ∀ {u v}, Adj u v → third v (third u v) = u
  /-- A set of darts that is closed under going around a face and crossing an edge is empty or everything. -/
  conn : ∀ S : ι → ι → Prop, (∀ {u v}, Adj u v → S u v → S v (third u v)) → (∀ {u v}, Adj u v → S u v → S v u) →
    ∀ {u v a b}, Adj u v → S u v → Adj a b → S a b
  exists_adj : ∀ u, ∃ v, Adj u v
  /-- There are at most `3 V - 6` edges, counted here in both directions. -/
  euler : ∀ D : Finset (ι × ι), (∀ p ∈ D, Adj p.1 p.2) → D.card + 12 ≤ 6 * Fintype.card ι

namespace Surface

variable {ι : Type*} [Fintype ι] (G : Surface ι)

/-- A set of faces, given by their darts. -/
def FaceSet (S : ι → ι → Prop) : Prop := ∀ {u v}, G.Adj u v → (S u v ↔ S v (G.third u v))

/-- `S` is the set of faces on the left of the triangle `u → v → w → u` (whose corners touch each other). -/
structure Region (u v w : ι) (S : ι → ι → Prop) : Prop where
  uv : G.Adj u v
  vw : G.Adj v w
  wu : G.Adj w u
  faceSet : G.FaceSet S
  /-- The darts with `S` on the left and not on the right are `u → v`, `v → w`, `w → u`. -/
  bounds : ∀ {a b}, G.Adj a b → ((S a b ∧ ¬ S b a) ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = u))

/-- `z` lies inside the region. -/
def Within (u v w : ι) (S : ι → ι → Prop) (z : ι) : Prop := z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ ∃ y, G.Adj z y ∧ S z y

/-- The nodes `J` between `u`, `v`, `w` are *stacked*: there are none, or one of them touches `u`, `v`, `w`, and the others are stacked in the three
smaller regions. Nodes in `J` touch only nodes in `J` and `u`, `v`, `w`. -/
inductive Stacked : ι → ι → ι → Set ι → Prop
  | empty (u v w : ι) : Stacked u v w ∅
  | insert {u v w d : ι} {A B C : Set ι} : G.Adj d u → G.Adj d v → G.Adj d w → d ∉ A → d ∉ B → d ∉ C →
      Disjoint A B → Disjoint B C → Disjoint A C →
      (∀ z ∈ A, ∀ y, G.Adj z y → y ∈ A ∨ y = u ∨ y = v ∨ y = d) →
      (∀ z ∈ B, ∀ y, G.Adj z y → y ∈ B ∨ y = v ∨ y = w ∨ y = d) →
      (∀ z ∈ C, ∀ y, G.Adj z y → y ∈ C ∨ y = w ∨ y = u ∨ y = d) →
      Stacked u v d A → Stacked v w d B → Stacked w u d C → Stacked u v w (insert d (A ∪ B ∪ C))

end Surface

/-- The core `L`, with the names `f`, is what the nodes `I` between the outer nodes `o` look like, with the nodes `J t` in the face `t`. -/
structure Surface.Describes {ι : Type*} [Fintype ι] (G : Surface ι) (o : Fin 3 → ι) (I : Set ι) (L : Leaf) (f : ℕ → ι) (J : ℕ × ℕ × ℕ → Set ι) : Prop where
  outer : ∀ i : Fin 3, f i = o i
  inj : ∀ a < L.k + 3, ∀ b < L.k + 3, f a = f b → a = b
  mem : ∀ a, 3 ≤ a → a < L.k + 3 → f a ∈ I
  nodup : L.faces.Nodup
  face_lt : ∀ t ∈ L.faces, t.1 < L.k + 3 ∧ t.2.1 < L.k + 3 ∧ t.2.2 < L.k + 3
  edge_lt : ∀ e ∈ L.edges, e.1 < L.k + 3 ∧ e.2 < L.k + 3
  /-- Touching nodes of the core are in the list of edges. -/
  edge : ∀ a < L.k + 3, ∀ b < L.k + 3, G.Adj (f a) (f b) → (a, b) ∈ L.edges ∨ (b, a) ∈ L.edges ∨ (a < 3 ∧ b < 3)
  sub : ∀ t ∈ L.faces, J t ⊆ I
  notMem : ∀ t ∈ L.faces, ∀ a < L.k + 3, f a ∉ J t
  disj : ∀ t ∈ L.faces, ∀ t' ∈ L.faces, t ≠ t' → Disjoint (J t) (J t')
  cover : ∀ z ∈ I, (∃ a, 3 ≤ a ∧ a < L.k + 3 ∧ f a = z) ∨ ∃ t ∈ L.faces, z ∈ J t
  stacked : ∀ t ∈ L.faces, G.Stacked (f t.1) (f t.2.1) (f t.2.2) (J t)
  closed : ∀ t ∈ L.faces, ∀ z ∈ J t, ∀ y, G.Adj z y → y ∈ J t ∨ y = f t.1 ∨ y = f t.2.1 ∨ y = f t.2.2

/-- The list `leaves k` contains all cores with `k` discs: in a region of a triangulation (with the sides as nodes `inl`) that is not stacked there is a smaller or equal region that is a core with
stacked discs in its faces, and the list contains it for every order `o` of its outer nodes. -/
def Complete (leaves : ℕ → List Leaf) : Prop :=
  ∀ (n : ℕ) (G : Surface (Fin 3 ⊕ Fin n)) (a b c : Fin 3 ⊕ Fin n) (S : Fin 3 ⊕ Fin n → Fin 3 ⊕ Fin n → Prop), G.Region a b c S →
    ¬ G.Stacked a b c {z | G.Within a b c S z} →
    ∃ u v w S', G.Region u v w S' ∧ (∀ x y, G.Adj x y → S' x y → S x y) ∧
      ∃ k, 3 ≤ k ∧ k ≤ {z | G.Within u v w S' z}.ncard ∧
        ∀ o : Fin 3 → Fin 3 ⊕ Fin n, Set.range o = {u, v, w} →
          ∃ L ∈ leaves k, L.k = k ∧ ∃ f J, G.Describes o {z | G.Within u v w S' z} L f J

/-! ### Overlapping discs -/

/-- The discs overlap or touch. -/
def Overlap (D E : Disc) : Prop := (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2 ≤ (D.r + E.r) ^ 2

/-- The disc `E` overlaps or touches the disc, or reaches the side, with the Lorentz vector `v`. -/
def Reaches (v : LVec) (E : Disc) : Prop :=
  -E.r ≤ v 0 * E.x + v 1 * E.y - (v 2 * (E.x ^ 2 + E.y ^ 2 - E.r ^ 2) + v 3) / 2

/-- Discs for the positions of stacked discs in a face: a disc that reaches the three nodes, and discs for the three smaller gaps, or nothing more. In the
latter case the disc stands for everything that is in the gap. -/
inductive Fill
  | leaf (E : Disc)
  | node (E : Disc) (a b c : Fill)

namespace Fill

/-- The discs reach what is around them. `p`, `q`, `s` say what reaching the three nodes of the gap means. -/
def Valid : (Disc → Prop) → (Disc → Prop) → (Disc → Prop) → Fill → Prop
  | p, q, s, leaf E => 0 ≤ E.r ∧ p E ∧ q E ∧ s E
  | p, q, s, node E a b c => (0 ≤ E.r ∧ p E ∧ q E ∧ s E) ∧ Valid p q (Overlap E) a ∧ Valid q s (Overlap E) b ∧ Valid s p (Overlap E) c

/-- The discs that may be used again and again have area at most `τ`. -/
def LeafLe (τ : ℝ) : Fill → Prop
  | leaf E => E.r ^ 2 ≤ τ
  | node _ a b c => LeafLe τ a ∧ LeafLe τ b ∧ LeafLe τ c

/-- What the other discs, used at most once each, have more than `τ`. -/
noncomputable def extra (τ : ℝ) : Fill → ℝ
  | leaf _ => 0
  | node E a b c => max 0 (E.r ^ 2 - τ) + extra τ a + extra τ b + extra τ c

end Fill

/-- In a region with outer nodes `v`, the core `L` with `N - L.k` stacked discs in its faces has less area than `N` other discs of the region, whose lists of radii are
described by `R`. -/
def LosesIn (v : Fin 3 → LVec) (R : List ℝ → Prop) (L : Leaf) (N : ℕ) : Prop :=
  ∃ (E : ℕ → Disc) (F : ℕ × ℕ × ℕ → Fill) (τ : ℝ) (g : List ℝ),
    let reach : ℕ → Disc → Prop := fun a D => if h : a < 3 then Reaches (v ⟨a, h⟩) D else Overlap (E a) D
    (∀ a, 3 ≤ a → a < L.k + 3 → 0 ≤ (E a).r) ∧ (∀ e ∈ L.edges, (3 ≤ e.2 → reach e.1 (E e.2)) ∧ (e.2 < 3 → reach e.2 (E e.1))) ∧
    (∀ t ∈ L.faces, (F t).Valid (reach t.1) (reach t.2.1) (reach t.2.2) ∧ (F t).LeafLe τ) ∧
    0 ≤ τ ∧ R g ∧ g.length = N ∧
    ((List.range L.k).map fun i => (E (i + 3)).r ^ 2).sum + (N - L.k : ℕ) * τ + (L.faces.map fun t => (F t).extra τ).sum < (g.map (· ^ 2)).sum

/-! ### The three kinds of regions -/

/-- **The whole triangle.** The outer nodes are the sides. The shapes `t 0 ≤ t 2 ≤ t 1` are enough: side `0` does not move, side `1` depends on `t 2`, side `2` on `t 1`. -/
def LosesT (T : Triangle) : Leaf → ℕ → Prop :=
  LosesIn (fun k => LVec.ofSide (T.normal k) 1) fun g => ∃ l : List GasketLabel, l.Nodup ∧ g = l.map fun a => (a.disc T).r

/-- The discs of the gasket between the incircle and corner `i`. -/
def InCorner (i : Fin 3) : GasketLabel → Prop
  | .incircle => False
  | .chain j _ => j = i
  | .gap j _ _ _ => j = i

/-- The nodes of a corner region: the disc has curvature `t²` and touches the horizontal axis at the origin from above; the sides meet at `(0, -2 / (1 - t²))`. -/
noncomputable def cornerNodes (t : ℝ) : Fin 3 → LVec :=
  ![![0, 1, t ^ 2, 0], ![-(2 * t) / (1 + t ^ 2), -(1 - t ^ 2) / (1 + t ^ 2), 0, 4 / (1 + t ^ 2)],
    ![2 * t / (1 + t ^ 2), -(1 - t ^ 2) / (1 + t ^ 2), 0, 4 / (1 + t ^ 2)]]

/-- **A corner region**: between two sides and a disc that touches both. It looks like the region between the incircle and corner `0` of a triangle `T` with the right angle there. -/
def LosesC (T : Triangle) : Leaf → ℕ → Prop :=
  LosesIn (cornerNodes (T.t 0)) fun g => ∃ l : List GasketLabel, l.Nodup ∧ (∀ a ∈ l, InCorner 0 a) ∧ g = l.map fun a => (a.disc T).r / T.t 0 ^ 2

/-- **A gap** between three nodes that touch each other, scaled so that the smallest disc is the unit disc at the origin (node `1`). Node `0` has curvature `k ≥ 0` (a side for `k = 0`), node `2` has curvature
`l = (s² - k) / (1 + k)`, and `s = √(k l + k + l)` is the curvature of the circle through the three contact points. -/
noncomputable def gapOf (k s : ℝ) : TriGap where
  v := ![![0, k + 1, k, k + 2], ![0, 0, 1, -1], ![2 * s / (1 + k), (s ^ 2 - 1) / (1 + k), (s ^ 2 - k) / (1 + k), (s ^ 2 - k) / (1 + k) + 2]]
  o := ![1, s, s, s]

def LosesG (k s : ℝ) : Leaf → ℕ → Prop :=
  LosesIn (gapOf k s).v fun g => ∃ l : List (List (Fin 3)), l.Nodup ∧ g = l.map fun p => 1 / ((gapOf k s).below p).child 2

/-- The shapes of gaps: `0 ≤ k ≤ l ≤ 1`, not all nodes are sides. -/
def GapShape (k s : ℝ) : Prop := 0 ≤ k ∧ 0 < s ∧ k ^ 2 + 2 * k ≤ s ^ 2 ∧ s ^ 2 ≤ 1 + 2 * k

end Cores

end Malfatti
