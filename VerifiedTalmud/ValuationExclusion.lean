import VerifiedTalmud.Catalog

namespace Talmud.ValuationExclusion
open Catalog
set_option autoImplicit false

def required (p : Person) (m a : Prop) := (p=«rabbi-shimon-b-lakish» ∧ m) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (m ∨ ¬a))

theorem divide (m a : Prop) : ¬(required «rabbi-shimon-b-lakish» m a ↔ required «rabbi-yochanan-b-napacha» m a) ↔ ¬m ∧ ¬a := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold required at *
  grind

theorem history (m : Prop) : ¬(required «rabbi-yochanan-b-napacha» m False ↔ required «rabbi-yochanan-b-napacha» m True) ↔ ¬m ∧ ( required «rabbi-shimon-b-lakish» m False ↔ required «rabbi-shimon-b-lakish» m True) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold required at *
  grind

end Talmud.ValuationExclusion
