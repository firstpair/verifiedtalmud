import VerifiedTalmud.Catalog

namespace Talmud.HouseholdGauge
open Catalog
set_option autoImplicit false

def prohibit (p : Person) (s i : Prop) := p=«rav» ∨ p=«rav-pappa» ∧ ¬s ∧ ¬i

theorem gap (s i : Prop) : prohibit «rav» s i ∧ ¬prohibit «rav-pappa» s i ↔ s ∨ i := by
  have distinct : «rav» ≠ «rav-pappa» := by decide
  unfold prohibit at *
  grind

theorem remove (s i : Prop) (h : ¬prohibit «rav-pappa» s i) : (prohibit «rav-pappa» False i ↔ ¬i) ∧ (prohibit «rav-pappa» s False ↔ ¬s) ∧ prohibit «rav» False False := by
  have distinct : «rav» ≠ «rav-pappa» := by decide
  unfold prohibit at *
  grind

end Talmud.HouseholdGauge
