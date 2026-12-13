import VerifiedTalmud.Catalog

namespace Talmud.RainHallel
open Catalog
set_option autoImplicit false

def rain (p : Person) (v f r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((v → r) ∧ (f → r))

theorem paths (v f r : Prop) (h : rain «rabbi-yochanan-b-napacha» v f r) : (v ∨ f → r) ∧ (¬r → ¬v ∧ ¬f) := by
  unfold rain at *
  grind

theorem shorter : rain «rabbi-yochanan-b-napacha» False True True ∧ ¬rain «rabbi-yochanan-b-napacha» False True False := by
  unfold rain at *
  grind

end Talmud.RainHallel
