import VerifiedTalmud.Catalog

namespace Talmud.AnimalPlatform
open Catalog
set_option autoImplicit false

def forbidden (p : Person) (w a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (w ∧ a)

theorem distinguish (w a : Prop) (h : w) : ¬forbidden «rabbi-yochanan-b-napacha» w a ↔ ¬a := by
  unfold forbidden at *
  grind

theorem platform (w a : Prop) (h : a) : (forbidden «rabbi-yochanan-b-napacha» w a ∧ ¬forbidden «rabbi-yochanan-b-napacha» (¬w) a) ↔ w := by
  unfold forbidden at *
  grind

end Talmud.AnimalPlatform
