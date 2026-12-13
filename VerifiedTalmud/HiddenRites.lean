import VerifiedTalmud.Catalog

namespace Talmud.HiddenRites
open Catalog
set_option autoImplicit false

def sources (p : Person) (h a s : Prop) := p=«rabbi-akiva» ∧ ((h ∨ a) ∧ (¬s ∨ a))

theorem occupied (h a : Prop) : sources «rabbi-akiva» h a True ↔ a := by
  unfold sources at *
  grind

theorem difference (h a : Prop) : (sources «rabbi-akiva» h a False ∧ ¬ sources «rabbi-akiva» h a True) ↔ h ∧ ¬a := by
  unfold sources at *
  grind

end Talmud.HiddenRites
