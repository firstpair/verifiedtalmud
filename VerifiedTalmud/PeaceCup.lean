import VerifiedTalmud.Catalog

namespace Talmud.PeaceCup
open Catalog
set_option autoImplicit false

def cup (p : Person) (w m b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (w ∧ b ∨ ¬w ∧ m)

theorem agree (m b : Prop) : (cup «rabbi-yochanan-b-napacha» True m b ↔ cup «rabbi-yochanan-b-napacha» False m b) ↔ (m ↔ b) := by
  unfold cup at *
  grind

theorem uncertain (w m b : Prop) (x : cup «rabbi-yochanan-b-napacha» w m b) (y : ¬m) : w ∧ b := by
  unfold cup at *
  grind

end Talmud.PeaceCup
