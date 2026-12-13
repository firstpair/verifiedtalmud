import VerifiedTalmud.Catalog
/-! Moed Katan 16b:24. SOURCE: Ira and David teach on different seats.
MODEL: two teaching periods. A suggested seat does not imply acceptance. -/
namespace Talmud.TeachersSeat
open Catalog

inductive Seat where | ground | cushions deriving DecidableEq
open Seat

def occupied (p : Person) (s : Seat) :=
  (p = «ira-the-jairite» ∧ s = cushions) ∨ (p = «king-david» ∧ s = ground)
def offered (p : Person) (s : Seat) := p = «king-david» ∧ s = cushions

theorem teacher (s : Seat) : occupied «ira-the-jairite» s ↔ s = cushions := by
  have h : «ira-the-jairite» ≠ «king-david» := by decide
  simp [occupied,h]

theorem successor (s : Seat) : occupied «king-david» s ↔ s = ground := by
  have h : «king-david» ≠ «ira-the-jairite» := by decide
  simp [occupied,h]

theorem proposal (s : Seat) : offered «king-david» s ↔ occupied «ira-the-jairite» s := by
  rw [teacher]
  simp [offered]

theorem declined : offered «king-david» cushions ∧ ¬occupied «king-david» cushions := by
  rw [successor]
  exact ⟨⟨rfl,rfl⟩, by decide⟩

end Talmud.TeachersSeat
