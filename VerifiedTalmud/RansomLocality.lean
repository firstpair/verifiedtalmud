import VerifiedTalmud.Catalog

namespace Talmud.RansomLocality
open Catalog
set_option autoImplicit false

def release (p : Person) (c r : Prop) := p=«abaye» ∧ c ∧ r

theorem test (c r : Prop) (a : c) : ¬release «abaye» c r ↔ ¬r := by
  unfold release at *
  grind

theorem contrast (c r w : Prop) (h : release «abaye» c r) : ¬(c ∧ w) ↔ ¬w := by
  unfold release at *
  grind

end Talmud.RansomLocality
