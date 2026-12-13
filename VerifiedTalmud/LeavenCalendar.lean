import VerifiedTalmud.Catalog

namespace Talmud.LeavenCalendar
open Catalog

/- SOURCE: Pesachim 5a:18–19.
MODELING: Test Akiva’s exclusion of the Festival day given that the chosen removal requires a prohibited labor. Compare only the eve and Festival possibilities. -/

def consistent (p : Person) (festival labor allowed : Prop) := p=Person.akiva ∧ (festival → labor → allowed)

theorem exclude (f : Prop) (h : consistent Person.akiva f True False) : ¬f := by
  unfold consistent at *
  grind

theorem limitCase (l a : Prop) : consistent Person.akiva True l a ↔ ¬l ∨ a := by
  unfold consistent at *
  grind

end Talmud.LeavenCalendar
