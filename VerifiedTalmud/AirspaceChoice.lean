import VerifiedTalmud.Catalog

namespace Talmud.AirspaceChoice
open Catalog
set_option autoImplicit false

def height (p : Person) (l d c : Prop) := p=«rabbah-b-nachmani» ∧ ((d ↔ l) ∧ (¬d → ¬c))

theorem above (l d c : Prop) (x : height «rabbah-b-nachmani» l d c) (q : c) : l ∧ d := by
  unfold height at *
  grind

theorem disputed (l d : Prop) : (height «rabbah-b-nachmani» l d True ∧ height «rabbah-b-nachmani» l d False) ↔ l ∧ d := by
  unfold height at *
  grind

end Talmud.AirspaceChoice
