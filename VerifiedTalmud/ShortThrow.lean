import VerifiedTalmud.Catalog

namespace Talmud.ShortThrow
open Catalog
set_option autoImplicit false

def throwing (p : Person) (a r l : Prop) := p=«rava» ∧ (l ↔ a ∧ r) ∨ p=«abaye» ∧ l

theorem mistake (a r : Prop) : (throwing «abaye» a r True ∧ throwing «rava» a r False) ↔ ¬a ∨ ¬r := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold throwing at *
  grind

theorem repair (a r : Prop) : (throwing «rava» True r False ∧ throwing «rava» a True False) ↔ ¬a ∧ ¬r := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold throwing at *
  grind

end Talmud.ShortThrow
