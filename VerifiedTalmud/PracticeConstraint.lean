import VerifiedTalmud.Catalog

namespace Talmud.PracticeConstraint
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:3:2.
MODELING: Judah acknowledges the competing assessment of dignity. His appeal to the ban on imitating foreign customs is a separate constraint. Test this conflict of reasons only. -/

def practiceConstraint (p : Person) (preferred : Prop) (foreign : Prop) (ban : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (preferred ∧ ¬(foreign ∧ ban))

theorem criterion (preferred : Prop) (foreign : Prop) : practiceConstraint «rabbi-yehudah-b-ilai» preferred foreign False ∧ ¬practiceConstraint «rabbi-yehudah-b-ilai» preferred foreign True ↔ preferred ∧ foreign := by
  unfold practiceConstraint at *
  grind

theorem consequence (preferred : Prop) (foreign : Prop) : practiceConstraint «rabbi-yehudah-b-ilai» preferred foreign True ↔ preferred ∧ ¬foreign := by
  unfold practiceConstraint at *
  grind

end Talmud.PracticeConstraint
