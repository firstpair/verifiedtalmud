import VerifiedTalmud.Catalog

namespace Talmud.SpiceLoss
open Catalog
set_option autoImplicit false

def reason (p : Person) (b l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (b ∨ l)

theorem distinguish (b l : Prop) (x : reason «rabbi-yochanan-b-napacha» b l) : (¬reason «rabbi-yochanan-b-napacha» False l ↔ b ∧ ¬l) ∧ (¬reason «rabbi-yochanan-b-napacha» b False ↔ l ∧ ¬b) := by
  unfold reason at *
  grind

theorem coexist (b l : Prop) : (reason «rabbi-yochanan-b-napacha» False l ∧ reason «rabbi-yochanan-b-napacha» b False) ↔ b ∧ l := by
  unfold reason at *
  grind

end Talmud.SpiceLoss
