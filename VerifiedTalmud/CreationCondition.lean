import VerifiedTalmud.Catalog

namespace Talmud.CreationCondition
open Catalog
set_option autoImplicit false

def condition (p : Person) (a k c : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((a → k) ∧ (¬a → c) ∧ ¬(k ∧ c))

theorem converse (a k c : Prop) (h : condition «rabbi-shimon-b-lakish» a k c) : (k ↔ a) ∧ (c ↔ ¬a) := by
  unfold condition at *
  grind

theorem exclusive (k c : Prop) : ¬(condition «rabbi-shimon-b-lakish» True k c ∧ condition «rabbi-shimon-b-lakish» False k c) ∧ ((condition «rabbi-shimon-b-lakish» True k c ∨ condition «rabbi-shimon-b-lakish» False k c) ↔ (k ↔ ¬c)) := by
  unfold condition at *
  grind

end Talmud.CreationCondition
