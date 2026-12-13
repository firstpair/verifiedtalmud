import VerifiedTalmud.Catalog

namespace Talmud.LocationAdvice
open Catalog
set_option autoImplicit false

def guidance (p : Person) (s i : Prop) := p=«abaye» ∧ (s ∨ i)

theorem deviation (s i : Prop) (x : guidance «abaye» s i) (h : ¬s) : i ∧ ¬guidance «abaye» s False := by
  unfold guidance at *
  grind

theorem test (s : Prop) : (guidance «abaye» s True ↔ guidance «abaye» s False) ↔ s := by
  unfold guidance at *
  grind

end Talmud.LocationAdvice
