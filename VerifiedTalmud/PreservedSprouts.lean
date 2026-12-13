import VerifiedTalmud.Catalog

namespace Talmud.PreservedSprouts
open Catalog
set_option autoImplicit false

def removeBoth (p : Person) (l s : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ¬l ∧ ¬s ∨ p=«rabban-gamliel» ∧ l ∧ ¬s

theorem identify (l s : Prop) : (removeBoth «rabbi-yehoshua-b-hananyah» l s ∨ removeBoth «rabban-gamliel» l s) ↔ ¬s := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabban-gamliel» := by decide
  unfold removeBoth at *
  grind

theorem missing (l s : Prop) (h : removeBoth «rabbi-yehoshua-b-hananyah» l s ∨ removeBoth «rabban-gamliel» l s ∨ (l ∧ s)) : (s → l) ∧ (¬l → removeBoth «rabbi-yehoshua-b-hananyah» l s) ∧ (l ∧ ¬s → removeBoth «rabban-gamliel» l s) := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabban-gamliel» := by decide
  unfold removeBoth at *
  grind

end Talmud.PreservedSprouts
