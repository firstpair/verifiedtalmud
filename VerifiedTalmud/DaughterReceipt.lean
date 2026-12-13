import VerifiedTalmud.Catalog

namespace Talmud.DaughterReceipt
open Catalog
set_option autoImplicit false

def dispute (p : Person) (d : Prop) := p=«rabbi-shimon-b-lakish» ∨ p=«rabbi-yochanan-b-napacha» ∧ d

theorem gap (d : Prop) : dispute «rabbi-shimon-b-lakish» d ∧ ¬dispute «rabbi-yochanan-b-napacha» d ↔ ¬d := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold dispute at *
  grind

theorem identify (p : Person) (d : Prop) (a : dispute p d) (h : ¬d) : p=«rabbi-shimon-b-lakish» ∧ dispute p True ∧ ¬dispute «rabbi-yochanan-b-napacha» d := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold dispute at *
  grind

end Talmud.DaughterReceipt
