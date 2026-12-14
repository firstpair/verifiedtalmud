import VerifiedTalmud.Catalog

namespace Talmud.WrittenHundred
open Catalog
set_option autoImplicit false

def binds (p : Person) (w d : Prop) := w ∨ p=«rabbi-yochanan-b-napacha» ∧ d

theorem division (w d : Prop) : (binds «rabbi-yochanan-b-napacha» w d ∧ ¬binds «rabbi-shimon-b-lakish» w d ↔ ¬w ∧ d) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold binds at *
  grind

theorem agreement (w d : Prop) : (binds «rabbi-yochanan-b-napacha» w d ↔ binds «rabbi-shimon-b-lakish» w d) ↔ (d → w) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold binds at *
  grind

end Talmud.WrittenHundred
