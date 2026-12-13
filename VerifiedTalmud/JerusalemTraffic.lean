import VerifiedTalmud.Catalog

namespace Talmud.JerusalemTraffic
open Catalog
set_option autoImplicit false

def claim (p : Person) (g r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬g → r)

theorem conflict (g r : Prop) (h : claim «rabbi-yochanan-b-napacha» g r) (x : ¬r) : g ∧ ¬ claim «rabbi-yochanan-b-napacha» False r := by
  unfold claim at *
  grind

theorem noConverse (g : Prop) : (claim «rabbi-yochanan-b-napacha» g True ∧ claim «rabbi-yochanan-b-napacha» g False) ↔ g := by
  unfold claim at *
  grind

end Talmud.JerusalemTraffic
