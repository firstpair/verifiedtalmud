import VerifiedTalmud.Catalog

namespace Talmud.SedimentWaiver
open Catalog
set_option autoImplicit false

def explanation (p : Person) (m d : Prop) := p=«abaye» ∧ ¬m ∧ ¬d ∨ p=«rav-pappa» ∧ m ∧ ¬d

theorem contrast (m d n e : Prop) (x : explanation «abaye» m d) (y : explanation «rav-pappa» n e) : (d ↔ e) ∧ ¬(m ↔ n) := by
  have distinct : «abaye» ≠ «rav-pappa» := by decide
  unfold explanation at *
  grind

theorem classify (m d : Prop) : (explanation «abaye» m d ∨ explanation «rav-pappa» m d) ↔ ¬d := by
  have distinct : «abaye» ≠ «rav-pappa» := by decide
  unfold explanation at *
  grind

end Talmud.SedimentWaiver
