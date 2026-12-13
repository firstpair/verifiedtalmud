import VerifiedTalmud.Catalog

namespace Talmud.SecondDayCapacity
open Catalog
set_option autoImplicit false

/- Hold Ravina’s exemption fixed. Only the next two proposals are in view. -/
def possible (authority : Person) (equalDays : Prop) :=
  equalDays ∨ authority ≠ «rabbi-yehudah-b-ilai»

theorem obstruction (d : Prop) :
    ¬possible «rabbi-yehudah-b-ilai» d ↔ ¬d := by simp [possible]

theorem dependence (p : Person) :
    (possible p True ∧ ¬possible p False) ↔ p = «rabbi-yehudah-b-ilai» := by
  simp [possible]

end Talmud.SecondDayCapacity
