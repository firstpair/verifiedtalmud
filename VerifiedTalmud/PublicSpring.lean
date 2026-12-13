import VerifiedTalmud.Catalog

namespace Talmud.PublicSpring
open Catalog
set_option autoImplicit false

def correction (p : Person) (b c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬b ∧ c

theorem incomplete (b c : Prop) : ¬correction «rabbi-yochanan-b-napacha» b c ↔ b ∨ ¬c := by
  unfold correction at *
  grind

theorem independent (b c : Prop) (h : correction «rabbi-yochanan-b-napacha» b c) : ¬b ∧ ¬correction «rabbi-yochanan-b-napacha» True c ∧ ¬correction «rabbi-yochanan-b-napacha» b False := by
  unfold correction at *
  grind

end Talmud.PublicSpring
