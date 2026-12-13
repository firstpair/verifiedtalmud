import VerifiedTalmud.Catalog

namespace Talmud.CarryingIntention
open Catalog
set_option autoImplicit false

def necessary (p : Person) (l t d : Prop) := p=«rabbi-yaakov-b-acha» ∧ ((l → t ∧ d))

theorem split (t d : Prop) : (¬necessary «rabbi-yaakov-b-acha» True t d ∧ necessary «rabbi-yaakov-b-acha» False t d) ↔ ¬t ∨ ¬d := by
  unfold necessary at *
  grind

theorem intent (t d i : Prop) (h : necessary «rabbi-yaakov-b-acha» True t d) : (¬(t ∧ d ∧ i) ↔ ¬i) ∧ necessary «rabbi-yaakov-b-acha» False t d := by
  unfold necessary at *
  grind

end Talmud.CarryingIntention
