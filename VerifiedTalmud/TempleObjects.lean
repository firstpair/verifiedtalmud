import VerifiedTalmud.Catalog

namespace Talmud.TempleObjects
open Catalog
set_option autoImplicit false

def accept (p : Person) (l d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (l ∧ d)

theorem stage (d : Prop) : (accept «rabbi-yochanan-b-napacha» True d ∧ ¬ accept «rabbi-yochanan-b-napacha» False d) ↔ d := by
  unfold accept at *
  grind

theorem restriction (l : Prop) (x : ¬ accept «rabbi-yochanan-b-napacha» l True) : ¬l ∧ ¬ accept «rabbi-yochanan-b-napacha» l False := by
  unfold accept at *
  grind

end Talmud.TempleObjects
