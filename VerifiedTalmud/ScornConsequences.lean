import VerifiedTalmud.Catalog

namespace Talmud.ScornConsequences
open Catalog
set_option autoImplicit false

def warnings (p : Person) (s h g : Prop) := p=«rabbi-shimon-b-lakish» ∧ (s → g) ∨ p=«rabbi-oshaya» ∧ (h → g)

theorem together (s h g : Prop) (a : warnings «rabbi-shimon-b-lakish» s h g) (b : warnings «rabbi-oshaya» s h g) : (s ∨ h → g) ∧ (¬g → ¬s ∧ ¬h) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-oshaya» := by decide
  unfold warnings at *
  grind

theorem apart : warnings «rabbi-shimon-b-lakish» True False True ∧ warnings «rabbi-oshaya» True False True ∧ warnings «rabbi-shimon-b-lakish» False True True ∧ warnings «rabbi-oshaya» False True True := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-oshaya» := by decide
  unfold warnings at *
  grind

end Talmud.ScornConsequences
