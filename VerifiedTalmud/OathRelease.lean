import VerifiedTalmud.Catalog

namespace Talmud.OathRelease
open Catalog
set_option autoImplicit false

def release (p : Person) (d o a : Prop) := p=«rav» ∧ (d → ¬o) ∧ (d → ¬a)

theorem combined (d o a : Prop) (x : release «rav» d o a) : o ∨ a → ¬d := by
  unfold release at *
  grind

theorem extra (d o : Prop) (x : d → ¬o) : release «rav» d o True ↔ ¬d := by
  unfold release at *
  grind

end Talmud.OathRelease
