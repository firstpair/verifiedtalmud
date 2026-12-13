import VerifiedTalmud.Catalog

namespace Talmud.CobblerBasting
open Catalog
set_option autoImplicit false

def distinction (p : Person) (s g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (s ∧ ¬g)

theorem professional (s g : Prop) (x : distinction «rabbi-yochanan-b-napacha» s g) : ¬(s ↔ g) ∧ ¬(s → g) := by
  unfold distinction at *
  grind

theorem objection (s g : Prop) (h : s) : ¬distinction «rabbi-yochanan-b-napacha» s s ∧ (distinction «rabbi-yochanan-b-napacha» s g ↔ ¬g) := by
  unfold distinction at *
  grind

end Talmud.CobblerBasting
