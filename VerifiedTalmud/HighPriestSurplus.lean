import VerifiedTalmud.Catalog

namespace Talmud.HighPriestSurplus
open Catalog
set_option autoImplicit false

def surplus (p : Person) (h d : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ d) ∨ (p=«rabbi-elazar-b-pedat» ∧ (d ↔ ¬h))

theorem objection (h : Prop) : surplus «rabbi-yochanan-b-napacha» h True ∧ ¬surplus «rabbi-elazar-b-pedat» h True ↔ h := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold surplus at *
  grind

theorem escape (h d : Prop) : surplus «rabbi-yochanan-b-napacha» h d ∧ surplus «rabbi-elazar-b-pedat» h d ↔ ¬h ∧ d := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold surplus at *
  grind

end Talmud.HighPriestSurplus
