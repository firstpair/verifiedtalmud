import VerifiedTalmud.Catalog

namespace Talmud.RampOrientation
open Catalog
set_option autoImplicit false

def face (p : Person) (n s : Prop) := p=«rava» ∧ (s ↔ n) ∨ p=«abaye» ∧ (s ↔ ¬n)

theorem opposed (n s : Prop) (h : face «rava» n s) : ¬face «abaye» n s ∧ face «abaye» n (¬s) := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold face at *
  grind

theorem select (s : Prop) (h : s) : face «rava» True s ∧ ¬face «abaye» True s ∧ face «abaye» False s := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold face at *
  grind

end Talmud.RampOrientation
