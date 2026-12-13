import VerifiedTalmud.Catalog

namespace Talmud.GiftWording
open Catalog
set_option autoImplicit false

def language (p : Person) (i g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (i → ¬g)

theorem exclude (i g : Prop) (h : language «rabbi-yochanan-b-napacha» i g) (x : g) : ¬i ∧ ¬language «rabbi-yochanan-b-napacha» True g := by
  unfold language at *
  grind

theorem remove (i : Prop) : (language «rabbi-yochanan-b-napacha» i True ∧ language «rabbi-yochanan-b-napacha» i False) ↔ ¬i := by
  unfold language at *
  grind

end Talmud.GiftWording
