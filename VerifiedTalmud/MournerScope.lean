import VerifiedTalmud.Catalog

namespace Talmud.MournerScope
open Catalog
set_option autoImplicit false

def reading (p : Person) (g m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (g ↔ m)

theorem distinguish (g h : Prop) (a : reading «rabbi-yochanan-b-napacha» g True) (b : reading «rabbi-yochanan-b-napacha» h False) : g ∧ ¬h ∧ ¬(g ↔ h) := by
  unfold reading at *
  grind

theorem reversal (g m : Prop) (h : reading «rabbi-yochanan-b-napacha» g m) : reading «rabbi-yochanan-b-napacha» (¬g) (¬m) ∧ ¬reading «rabbi-yochanan-b-napacha» (¬g) m := by
  unfold reading at *
  grind

end Talmud.MournerScope
