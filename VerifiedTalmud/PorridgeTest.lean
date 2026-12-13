import VerifiedTalmud.Catalog

namespace Talmud.PorridgeTest
open Catalog
set_option autoImplicit false

def explanation (p : Person) (r a : Prop) := p=«abaye» ∧ ((r → a))

theorem refute (r : Prop) (x : explanation «abaye» r False) : ¬r ∧ ¬explanation «abaye» True False := by
  unfold explanation at *
  grind

theorem limit (a : Prop) : (explanation «abaye» True a ∧ explanation «abaye» False a) ↔ a := by
  unfold explanation at *
  grind

end Talmud.PorridgeTest
