import VerifiedTalmud.Catalog

namespace Talmud.WestWind
open Catalog
set_option autoImplicit false

def direction (p : Person) (w d a : Prop) := p=«rabbi-akiva» ∧ ((a ↔ d ∧ ¬w))

theorem distance (w a : Prop) : (direction «rabbi-akiva» w True a ∧ direction «rabbi-akiva» w False a) ↔ w ∧ ¬a := by
  unfold direction at *
  grind

theorem move (w d : Prop) : (direction «rabbi-akiva» w d False ∧ direction «rabbi-akiva» False d True) ↔ w ∧ d := by
  unfold direction at *
  grind

end Talmud.WestWind
