import VerifiedTalmud.Catalog

namespace Talmud.OxVisibility
open Catalog
set_option autoImplicit false

def responsible (p : Person) (n d : Prop) := p=«rava» ∧ (¬n ∨ ¬d)

theorem daylight (n : Prop) : (responsible «rava» n False ∧ ¬responsible «rava» n True) ↔ n := by
  unfold responsible at *
  grind

theorem capacity (d : Prop) : (responsible «rava» False d ∧ responsible «rava» True d) ↔ ¬d := by
  unfold responsible at *
  grind

end Talmud.OxVisibility
