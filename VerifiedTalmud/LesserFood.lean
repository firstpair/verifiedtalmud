import VerifiedTalmud.Catalog

namespace Talmud.LesserFood
open Catalog
set_option autoImplicit false

def caseRule (p : Person) (d u r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d ∨ u → r))

theorem doubt (d r : Prop) (x : caseRule «rabbi-yochanan-b-napacha» d True r) : r ∧ caseRule «rabbi-yochanan-b-napacha» (¬d) True r := by
  unfold caseRule at *
  grind

theorem stronger (d u : Prop) : ((d → False) ∧ ¬caseRule «rabbi-yochanan-b-napacha» d u False) ↔ ¬d ∧ u := by
  unfold caseRule at *
  grind

end Talmud.LesserFood
