import VerifiedTalmud.Catalog

namespace Talmud.ConvertDebtWaiver
open Catalog
set_option autoImplicit false

def waiver (p : Person) (_l w s : Prop) := p=«rabbi-akiva» ∧ ¬w ∧ s ∨ p=«rabbi-yose-hagelili» ∧ w ∧ ¬s

theorem opposed (l w s : Prop) (x : waiver «rabbi-akiva» l w s ∨ waiver «rabbi-yose-hagelili» l w s) : (w ↔ ¬s) ∧ (s ↔ waiver «rabbi-akiva» l w s) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yose-hagelili» := by decide
  unfold waiver at *
  grind

theorem strength (l w s : Prop) : (waiver «rabbi-akiva» l w s ↔ waiver «rabbi-akiva» (¬l) w s) ∧ ¬(waiver «rabbi-akiva» l w s ∧ waiver «rabbi-yose-hagelili» (¬l) w s) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yose-hagelili» := by decide
  unfold waiver at *
  grind

end Talmud.ConvertDebtWaiver
