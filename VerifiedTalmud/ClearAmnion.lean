import VerifiedTalmud.Catalog

namespace Talmud.ClearAmnion
open Catalog
set_option autoImplicit false

def birth (p : Person) (c : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬c ∨ p=«rabbi-yehoshua-b-levi»

theorem agreement (c : Prop) : (birth «rabbi-shimon-b-lakish» c ↔ birth «rabbi-yehoshua-b-levi» c) ↔ ¬c := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold birth at *
  grind

theorem uncertain (c d : Prop) (h : c ↔ ¬d) : ¬(birth «rabbi-shimon-b-lakish» c ∧ birth «rabbi-shimon-b-lakish» d) ∧ birth «rabbi-yehoshua-b-levi» c ∧ birth «rabbi-yehoshua-b-levi» d := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold birth at *
  grind

end Talmud.ClearAmnion
