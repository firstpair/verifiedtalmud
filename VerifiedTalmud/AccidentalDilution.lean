import VerifiedTalmud.Catalog

namespace Talmud.AccidentalDilution
open Catalog
set_option autoImplicit false

def extensionRule (p : Person) (t i a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((t ∨ a) ∧ ¬i)

theorem scope (t i : Prop) : (extensionRule «rabbi-yochanan-b-napacha» t i True ∧ ¬extensionRule «rabbi-yochanan-b-napacha» t i False) ↔ ¬t ∧ ¬i := by
  unfold extensionRule at *
  grind

theorem reverse (t i a : Prop) (h : extensionRule «rabbi-yochanan-b-napacha» t i a) : ¬extensionRule «rabbi-yochanan-b-napacha» t (¬i) a ∧ extensionRule «rabbi-yochanan-b-napacha» (¬t) i True := by
  unfold extensionRule at *
  grind

end Talmud.AccidentalDilution
