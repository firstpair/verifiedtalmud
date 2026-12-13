import VerifiedTalmud.Catalog

namespace Talmud.BreadInterruption
open Catalog
set_option autoImplicit false

def interruption (p : Person) (s b : Prop) := p=«rav» ∧ (b ↔ s) ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬b

theorem salt (s b : Prop) : (interruption «rav» s b ∧ ¬interruption «rabbi-yochanan-b-napacha» s b) ↔ s ∧ b := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold interruption at *
  grind

theorem agreement (s : Prop) : (interruption «rav» s False ∧ interruption «rabbi-yochanan-b-napacha» s False) ↔ ¬s := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold interruption at *
  grind

end Talmud.BreadInterruption
