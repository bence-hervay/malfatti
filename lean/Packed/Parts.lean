import Packed.Check

/-!
# A core in several theorems

`checkCore` for a core with thousands of cells is one long evaluation, and the kernel keeps all intermediate results until it ends. Here the same check is put together from theorems about parts of a table, so that
the kernel can forget one part before it begins with the next one. Parts of a table are addressed with `Table.left` and `Table.right`, so the numbers in the tables are not repeated.
-/

namespace Malfatti

namespace Cores

namespace Packed

/-- The first half of a table. -/
def Table.left : Table → Table
  | .split _ _ _ l _ => l
  | t => t

/-- The second half of a table. -/
def Table.right : Table → Table
  | .split _ _ _ _ r => r
  | t => t

/-- The table is cut at the edge `e`, in the point `a`. -/
def Table.isCut (e : Nat) (a : Param) : Table → Bool
  | .split _ e' a' _ _ => Nat.beq e' e && (Nat.beq a'.p a.p && Nat.beq a'.q a.q)
  | _ => false

theorem Table.eq_of_isCut {e : Nat} {a : Param} : ∀ {t : Table}, t.isCut e a = true → ∃ c, t = .split c e a t.left t.right
  | .split c e' ⟨p', q'⟩ l r, h => by
    simp only [Table.isCut, Bool.and_eq_true] at h
    obtain ⟨p, q⟩ := a
    obtain rfl := Nat.eq_of_beq_eq_true h.1
    obtain rfl := Nat.eq_of_beq_eq_true h.2.1
    obtain rfl := Nat.eq_of_beq_eq_true h.2.2
    exact ⟨c, rfl⟩
  | .out, h => by simp [Table.isCut] at h
  | .stop _, h => by simp [Table.isCut] at h

variable {sh : Param → Nat → Shape} {ok : Param → Shape → Bool} {win : Cell → Win → Shape → Shape → Shape → Bool}

/-- There is a certificate for the part `t` of a table, with these discs at its corners. -/
def Won (sh : Param → Nat → Shape) (ok : Param → Shape → Bool) (win : Cell → Win → Shape → Shape → Shape → Bool) (t : Table) (d₀ d₁ d₂ : Shape) : Prop :=
  ∃ s, walk sh ok win t s d₀ d₁ d₂ = true

theorem Won.cut0 {t : Table} {a : Param} {D : Nat} {d₀ d₁ d₂ : Shape} (ht : t.isCut 0 a = true) (ha : ok a (sh a D) = true)
    (hl : Won sh ok win t.left d₀ (sh a D) d₂) (hr : Won sh ok win t.right (sh a D) d₁ d₂) : Won sh ok win t d₀ d₁ d₂ := by
  obtain ⟨c, h⟩ := Table.eq_of_isCut ht
  obtain ⟨s, hs⟩ := hl
  obtain ⟨s', hs'⟩ := hr
  exact ⟨.cut D s s', by rw [h]; simp [walk, ha, hs, hs']⟩

theorem Won.cut1 {t : Table} {a : Param} {D : Nat} {d₀ d₁ d₂ : Shape} (ht : t.isCut 1 a = true) (ha : ok a (sh a D) = true)
    (hl : Won sh ok win t.left d₁ (sh a D) d₀) (hr : Won sh ok win t.right (sh a D) d₂ d₀) : Won sh ok win t d₀ d₁ d₂ := by
  obtain ⟨c, h⟩ := Table.eq_of_isCut ht
  obtain ⟨s, hs⟩ := hl
  obtain ⟨s', hs'⟩ := hr
  exact ⟨.cut D s s', by rw [h]; simp [walk, ha, hs, hs']⟩

theorem Won.cut2 {t : Table} {a : Param} {D : Nat} {d₀ d₁ d₂ : Shape} (ht : t.isCut 2 a = true) (ha : ok a (sh a D) = true)
    (hl : Won sh ok win t.left d₂ (sh a D) d₁) (hr : Won sh ok win t.right (sh a D) d₀ d₁) : Won sh ok win t d₀ d₁ d₂ := by
  obtain ⟨c, h⟩ := Table.eq_of_isCut ht
  obtain ⟨s, hs⟩ := hl
  obtain ⟨s', hs'⟩ := hr
  exact ⟨.cut D s s', by rw [h]; simp [walk, ha, hs, hs']⟩

theorem Won.cut3 {t : Table} {a : Param} {D : Nat} {d₀ d₁ d₂ : Shape} (ht : t.isCut 3 a = true) (ha : ok a (sh a D) = true)
    (hl : Won sh ok win t.left d₀ (sh a D) (sh a D)) (hr : Won sh ok win t.right (sh a D) d₁ d₁) : Won sh ok win t d₀ d₁ d₂ := by
  obtain ⟨c, h⟩ := Table.eq_of_isCut ht
  obtain ⟨s, hs⟩ := hl
  obtain ⟨s', hs'⟩ := hr
  exact ⟨.cut D s s', by rw [h]; simp [walk, ha, hs, hs']⟩

/-- There are certificates for all tables in the list. -/
def WonRoots (sh : Param → Nat → Shape) (ok : Param → Shape → Bool) (win : Cell → Win → Shape → Shape → Shape → Bool) (rs : List Root) : Prop := ∃ bs, walkRoots sh ok win rs bs = true

theorem WonRoots.nil : WonRoots sh ok win [] := ⟨[], rfl⟩

/-- The table of the first root of a list, and the other roots. -/
def first : List Root → Table
  | [] => .out
  | r :: _ => r.table

def others : List Root → List Root
  | [] => []
  | _ :: rs => rs

/-- The first root of a list has these corners. -/
def begins (a₀ a₁ a₂ : Param) : List Root → Bool
  | [] => false
  | r :: _ => decide (r.a₀ = a₀) && (decide (r.a₁ = a₁) && decide (r.a₂ = a₂))

theorem WonRoots.cons {rs : List Root} {a₀ a₁ a₂ : Param} {D₀ D₁ D₂ : Nat} (hr : begins a₀ a₁ a₂ rs = true) (h₀ : ok a₀ (sh a₀ D₀) = true) (h₁ : ok a₁ (sh a₁ D₁) = true)
    (h₂ : ok a₂ (sh a₂ D₂) = true) (h : Won sh ok win (first rs) (sh a₀ D₀) (sh a₁ D₁) (sh a₂ D₂)) (hs : WonRoots sh ok win (others rs)) : WonRoots sh ok win rs := by
  match rs, hr with
  | r :: rs, hr =>
    simp only [begins, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    obtain ⟨s, h⟩ := h
    obtain ⟨bs, hs⟩ := hs
    exact ⟨⟨D₀, D₁, D₂, s⟩ :: bs, by simp only [first, others] at h hs; simp [walkRoots, h₀, h₁, h₂, h, hs]⟩

/-- A core whose tables are won part by part. -/
theorem beaten_of_roots {K : Kind} {roots : List Root} {L : Leaf} (F : List Check.Tree) (m low : Nat) (h : (fits L F m && (Nat.ble low 0x1000000 && Nat.ble m 0x400)) = true)
    (hr : WonRoots (shape K (job L F m)) (Packed.ok (job L F m) low) (Packed.win K (job L F m) low) roots) : Beaten K roots L := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨bs, hr⟩ := hr
  exact ⟨⟨F, m, low, bs⟩, by simp only [checkCore, Bool.and_eq_true]; exact ⟨h.1, h.2.1, h.2.2, hr⟩⟩

end Packed

end Cores

end Malfatti
