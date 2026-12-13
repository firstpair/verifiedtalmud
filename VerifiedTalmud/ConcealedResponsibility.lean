import VerifiedTalmud.Catalog

namespace Talmud.ConcealedResponsibility
open Catalog
set_option autoImplicit false

def responsibility (p : Person) (j y : Prop) := p=«rabbi-shimon-b-lakish» ∧ j ∨ p=«rabbi-levi» ∧ ¬y

theorem change (j y : Prop) (x : responsibility «rabbi-shimon-b-lakish» j y) (k : responsibility «rabbi-levi» j y) : ¬(j ↔ y) ∧ (y → j) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-levi» := by decide
  unfold responsibility at *
  grind

theorem uniform (b : Prop) : ¬(responsibility «rabbi-shimon-b-lakish» b b ∧ responsibility «rabbi-levi» b b) ∧ (responsibility «rabbi-shimon-b-lakish» b b ∨ responsibility «rabbi-levi» b b) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-levi» := by decide
  unfold responsibility at *
  grind

end Talmud.ConcealedResponsibility
