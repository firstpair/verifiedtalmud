import VerifiedTalmud.Catalog

namespace Talmud.PublicDecree
open Catalog
set_option autoImplicit false

def scope (p : Person) (d f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬d ∧ ¬f)

theorem publicCase (d f : Prop) : (¬d ∧ ¬scope «rabbi-yochanan-b-napacha» d f) ↔ ¬d ∧ f := by
  unfold scope at *
  grind

theorem relief (d f : Prop) : (¬scope «rabbi-yochanan-b-napacha» d f ∧ scope «rabbi-yochanan-b-napacha» False f) ↔ d ∧ ¬f := by
  unfold scope at *
  grind

end Talmud.PublicDecree
