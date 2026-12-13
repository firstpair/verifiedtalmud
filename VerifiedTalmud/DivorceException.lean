import VerifiedTalmud.Catalog

namespace Talmud.DivorceException
open Catalog
set_option autoImplicit false

def extension (p : Person) (d o : Prop) := p=«abaye» ∧ d ∧ ¬o ∨ p=«rava» ∧ ¬d ∧ o

theorem independent (d o : Prop) (x : extension «abaye» d o ∨ extension «rava» d o) : ¬(d ↔ o) ∧ (extension «abaye» d o ↔ d) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold extension at *
  grind

theorem limit (d o : Prop) : (¬ extension «abaye» d o ∧ ¬ extension «rava» d o) ↔ (d ↔ o) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold extension at *
  grind

end Talmud.DivorceException
