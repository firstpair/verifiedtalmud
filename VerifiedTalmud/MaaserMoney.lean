import VerifiedTalmud.Catalog

namespace Talmud.MaaserMoney
open Catalog
set_option autoImplicit false

def acquire (p : Person) (d : Prop) := p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-elazar-b-pedat» ∧ d

theorem gap (d : Prop) : acquire «rabbi-yochanan-b-napacha» d ∧ ¬acquire «rabbi-elazar-b-pedat» d ↔ ¬d := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold acquire at *
  grind

theorem common (d : Prop) : acquire «rabbi-yochanan-b-napacha» d ∧ acquire «rabbi-elazar-b-pedat» d ↔ d := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold acquire at *
  grind

end Talmud.MaaserMoney
