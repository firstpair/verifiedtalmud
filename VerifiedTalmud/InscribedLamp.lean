import VerifiedTalmud.Catalog

namespace Talmud.InscribedLamp
open Catalog
set_option autoImplicit false

def move (p : Person) (f g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (f ∧ ¬g)

theorem memory (f g : Prop) : (f ∧ ¬move «rabbi-yochanan-b-napacha» f g) ↔ f ∧ g := by
  unfold move at *
  grind

theorem effect (g : Prop) : (move «rabbi-yochanan-b-napacha» True g ↔ move «rabbi-yochanan-b-napacha» False g) ↔ g := by
  unfold move at *
  grind

end Talmud.InscribedLamp
