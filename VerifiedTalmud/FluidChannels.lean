import VerifiedTalmud.Catalog

namespace Talmud.FluidChannels
open Catalog
set_option autoImplicit false

def nasal (p : Person) (m : Prop) := p=«rabbi-yochanan-b-napacha» ∨ (p=«rav» ∧ m)

theorem route (m : Prop) : (nasal «rabbi-yochanan-b-napacha» m ∧ ¬nasal «rav» m) ↔ ¬m := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav» := by decide
  unfold nasal at *
  grind

theorem omission : nasal «rabbi-yochanan-b-napacha» True ∧ nasal «rabbi-yochanan-b-napacha» False ∧ ¬(nasal «rav» True ↔ nasal «rav» False) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav» := by decide
  unfold nasal at *
  grind

end Talmud.FluidChannels
