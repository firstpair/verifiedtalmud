import VerifiedTalmud.Catalog

/-!
Menachot 98b:4–99a:9. Keep relative position, fit and use separate.
MODELING: whole cubits for the longitudinal comparison, half cubits
for the transverse calculation. Projection tests are necessary width
conditions. They do not prove that the full plan was buildable.
-/
namespace Talmud.SanctuaryRows
open Catalog

def side (maker : Person) (n : Nat) := maker = «king-solomon» ∧ n = 5
def center (maker : Person) (n : Nat) := maker = moses ∧ n = 1

theorem relative_center (a n : Nat) (h : side «king-solomon» a)
    (m : center moses n) :
    a+n+a = 11 ∧ (∀ i : Nat, i < 11 → (i = 10-i ↔ i = a)) := by
  rw [h.2,m.2]
  exact ⟨rfl, fun i k => by omega⟩

theorem half_and_third (hall inner line : Nat) (h : 2 * line = hall) :
    3 * line = hall + inner ↔ 2 * inner = hall := by omega

def occupies (authority : Person) (tables clearance : Nat) :=
  if authority = rabi then 2 * tables + clearance else tables + clearance

theorem axial_capacity (n c : Nat) (h : side «king-solomon» n) :
    (occupies rabi (n+n) c ≤ 20 ↔ c = 0) ∧
    (occupies rabi n c ≤ 20 ↔ c ≤ 10) := by
  simp [occupies,h.2]
  omega

/-- The orientation rotates each two-by-one footprint. -/
def transverse (p : Person) (n gap : Nat) :=
  if p = «rabbi-elazar-b-shimon» then 2 * n + gap else n + gap

theorem single_row (n g : Nat) (h : side «king-solomon» n) :
    10 < transverse «rabbi-elazar-b-shimon» (n+n) g ∧
    (transverse «rabbi-elazar-b-shimon» n g ≤ 10 ↔ g = 0) := by
  simp [transverse,h.2]
  omega

theorem extra_table (n t c : Nat) (h : side «king-solomon» n)
    (m : center moses t) :
    20 < occupies rabi (n+n+t) c ∧
    10 < transverse «rabbi-elazar-b-shimon» (n+n+t) c := by
  simp [occupies,transverse,h.2,m.2]
  omega

inductive Layout | aligned | offset deriving DecidableEq
open Layout

/-- Units now half cubits. Two row widths plus three clearances.
The offset model removes just the middle table from this projection. -/
def width (p : Person) (l : Layout) (wall left right : Nat) :=
  wall + 2 + left + (if p = moses ∧ l = aligned then 2 else 0) + right + 2

theorem aligned_limit (w a b : Nat) :
    width moses aligned w a b ≤ 20 ↔ w + a + b ≤ 14 := by
  simp [width]
  omega

theorem offset_only (w a b : Nat) :
    (width moses offset w a b ≤ 20 ∧ 20 < width moses aligned w a b) ↔
    w+a+b = 15 ∨ w+a+b = 16 := by
  simp [width]
  omega

theorem half_cubit (l : Layout) :
    (width moses l 5 5 5 ≤ 20 ↔ l = offset) ∧
    width moses aligned 5 5 5 = 21 ∧ width moses offset 5 5 5 = 19 := by
  cases l <;> decide

theorem uniform_gap (gap : Nat) :
    (width moses aligned gap gap gap ≤ 20 ↔ gap ≤ 4) ∧
    (width moses offset gap gap gap ≤ 20 ↔ gap ≤ 5) := by
  simp [width]
  omega

/- SOURCE: the plural of “tables” may include the two staging tables.
Only the table used for continuous display is in dispute here. -/
inductive Table | original | additional (i : Fin 10) | entry | exitHall deriving DecidableEq
open Table
def display (p : Person) (t : Table) :=
  t = original ∨ (p = «rabbi-elazar-b-shamua» ∧ ∃ i, t = additional i)

def touches (p : Person) (t : Table) :=
  display p t ∨ (p = «rabbi-yose-b-yehudah» ∧ (t = entry ∨ t = exitHall))

theorem disputed_display (t : Table) :
    (display «rabbi-elazar-b-shamua» t ∧ ¬display «rabbi-yose-b-yehudah» t) ↔
    ∃ i, t = additional i := by
  have ne : «rabbi-yose-b-yehudah» ≠ «rabbi-elazar-b-shamua» := by decide
  cases t <;> simp [display,ne]

theorem three_tables (t : Table) :
    touches «rabbi-yose-b-yehudah» t ↔ t = original ∨ t = entry ∨ t = exitHall := by
  have ne : «rabbi-yose-b-yehudah» ≠ «rabbi-elazar-b-shamua» := by decide
  simp [touches,display,ne]

theorem plurality_without_extra_display :
    (∃ t u, t ≠ u ∧ touches «rabbi-yose-b-yehudah» t ∧ touches «rabbi-yose-b-yehudah» u) ∧
    (∀ t, display «rabbi-yose-b-yehudah» t ↔ t = original) := by
  have ne : «rabbi-yose-b-yehudah» ≠ «rabbi-elazar-b-shamua» := by decide
  exact ⟨⟨entry,exitHall,by decide,(three_tables _).mpr (.inr (.inl rfl)),
      (three_tables _).mpr (.inr (.inr rfl))⟩,by simp [display,ne]⟩

/-- Use zero for silver and one for gold. The staging tables are
made of different metals. The central table is gold. -/
def noDescent (p : Person) (before after : Fin 2) :=
  p = «rabbi-yose-b-yehudah» ∧ before.val ≤ 1 ∧ 1 ≤ after.val

theorem staging_order (before after : Fin 2) (ne : before ≠ after) :
    noDescent «rabbi-yose-b-yehudah» before after ↔ before.val = 0 ∧ after.val = 1 := by
  simp only [noDescent,eq_self,true_and]
  omega

end Talmud.SanctuaryRows
