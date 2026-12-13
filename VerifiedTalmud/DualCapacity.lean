import VerifiedTalmud.Catalog

namespace Talmud.DualCapacity
open Catalog
set_option autoImplicit false

def sites (p : Person) (m a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ m ∧ ¬a ∨ p=«rabbi-yehoshua-b-levi» ∧ m ∧ a

theorem agreement (m a : Prop) (h : sites «rabbi-yochanan-b-napacha» m a ∨ sites «rabbi-yehoshua-b-levi» m a) : m ∧ (a ↔ sites «rabbi-yehoshua-b-levi» m a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold sites at *
  grind

theorem scope (m a : Prop) : (¬sites «rabbi-yochanan-b-napacha» m a ∧ ¬sites «rabbi-yehoshua-b-levi» m a) ↔ ¬m := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold sites at *
  grind

end Talmud.DualCapacity
