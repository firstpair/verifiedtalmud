import VerifiedTalmud.Catalog

namespace Talmud.CourtEmbarrassment
open Catalog
set_option autoImplicit false

def reason (p : Person) (w g b : Prop) := p=«rabbi-meir» ∧ ((b ↔ w ∨ g))

theorem source (w g b : Prop) (h : reason «rabbi-meir» w g b) (n : ¬g) : b ↔ w := by
  unfold reason at *
  grind

theorem outcome : reason «rabbi-meir» True False True ∧ reason «rabbi-meir» False True True := by
  unfold reason at *
  grind

end Talmud.CourtEmbarrassment
