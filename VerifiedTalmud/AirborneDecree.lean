import VerifiedTalmud.Catalog

namespace Talmud.AirborneDecree
open Catalog
set_option autoImplicit false

def decree (p : Person) (r a s : Prop) := p=«abaye» ∧ ((a ↔ r) ∧ ¬s)

theorem risk (r a s : Prop) (x : decree «abaye» r a s) : ((a ↔ s) ↔ ¬r) ∧ (a → ¬s) := by
  unfold decree at *
  grind

theorem release (r a s : Prop) (x : decree «abaye» r a s) : decree «abaye» False s s ∧ (r → ¬decree «abaye» False a s) := by
  unfold decree at *
  grind

end Talmud.AirborneDecree
