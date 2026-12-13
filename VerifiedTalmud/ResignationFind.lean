import VerifiedTalmud.Catalog

namespace Talmud.ResignationFind
open Catalog
set_option autoImplicit false

def adult (p : Person) (d f c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d → f) ∧ (¬d → c) ∧ ¬(f ∧ c))

theorem dependency (d f c : Prop) (x : adult «rabbi-yochanan-b-napacha» d f c) : (f ↔ d) ∧ (c ↔ ¬d) := by
  unfold adult at *
  grind

theorem transition (d f c g h : Prop) (x : adult «rabbi-yochanan-b-napacha» d f c) (y : adult «rabbi-yochanan-b-napacha» (¬d) g h) : (f ↔ h) ∧ (g ↔ c) := by
  unfold adult at *
  grind

end Talmud.ResignationFind
