import VerifiedTalmud.Catalog

namespace Talmud.AttributionCapacity
open Catalog
set_option autoImplicit false

def permits (p : Person) (s a : Prop) := p=«rabbi-meir» ∧ (s ∨ a)

theorem dispute (s a : Prop) : (permits «rabbi-meir» s a ∧ ¬a) ↔ s ∧ ¬a := by
  unfold permits at *
  grind

theorem agree (s a : Prop) (h : a → s) : (permits «rabbi-meir» s a ↔ a) ↔ (s ↔ a) := by
  unfold permits at *
  grind

end Talmud.AttributionCapacity
