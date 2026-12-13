import VerifiedTalmud.Catalog

namespace Talmud.GrainReminder
open Catalog
set_option autoImplicit false

def reminder (p : Person) (h g s : Prop) := p=«rava» ∧ (h ∧ g ∧ s)

theorem gap (h g s : Prop) (x : h) : ¬reminder «rava» h g s ↔ ¬g ∨ ¬s := by
  unfold reminder at *
  grind

theorem repair (h g s : Prop) (x : h) (y : ¬reminder «rava» h g s) : (reminder «rava» h True s ∧ ¬reminder «rava» h g True) ↔ s := by
  unfold reminder at *
  grind

end Talmud.GrainReminder
