import VerifiedTalmud.Catalog

namespace Talmud.FreedomException
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:6:2.
MODELING: Yose the Galilean’s ordinary ban yields in the stated mixture case for the benefit of the children. Model only this route to an exception. -/

def freedomException (p : Person) (mixed : Prop) (benefit : Prop) := p=«rabbi-yose-hagelili» ∧ (mixed ∧ benefit)

theorem criterion (mixed : Prop) : freedomException «rabbi-yose-hagelili» mixed True ∧ ¬freedomException «rabbi-yose-hagelili» mixed False ↔ mixed := by
  unfold freedomException at *
  grind

theorem consequence (mixed : Prop) (benefit : Prop) (other : Prop) : freedomException «rabbi-yose-hagelili» mixed (benefit ∨ other) ↔ freedomException «rabbi-yose-hagelili» mixed benefit ∨ freedomException «rabbi-yose-hagelili» mixed other := by
  unfold freedomException at *
  grind

end Talmud.FreedomException
