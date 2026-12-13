import VerifiedTalmud.Catalog

namespace Talmud.LaborerCalendar
open Catalog

/- SOURCE: Ketubot 62a:9.
MODELING: Yose ben Hanina distinguishes local and out-of-town laborers. Add the stated weekly frequencies over disjoint complete weeks in either setting. -/

def laborerCalendar (p : Person) (home : Nat) (away : Nat) (total : Nat) := p=«rabbi-yose-b-chanina» ∧ (total=2*home+away)

theorem criterion (home : Nat) (away : Nat) (total : Nat) (h : laborerCalendar «rabbi-yose-b-chanina» home away total) : total-(home+away)=home := by
  unfold laborerCalendar at *
  grind

theorem consequence (home : Nat) (away : Nat) (total : Nat) (h : laborerCalendar «rabbi-yose-b-chanina» home away total) : total=2*(home+away) ↔ away=0 := by
  unfold laborerCalendar at *
  grind

end Talmud.LaborerCalendar
