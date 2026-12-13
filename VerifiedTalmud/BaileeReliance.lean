import VerifiedTalmud.Catalog

namespace Talmud.BaileeReliance
open Catalog
set_option autoImplicit false

def firstReport (p : Person) (c t e : Prop) := p=«rava» ∧ (c → (e ↔ t))

theorem ambiguous (c t : Prop) : firstReport «rava» c t True ∧ firstReport «rava» c t False ↔ ¬c := by
  unfold firstReport at *
  grind

theorem recover (c t u : Prop) (a : firstReport «rava» c t True) (b : firstReport «rava» c u False) : c → t ∧ ¬u := by
  unfold firstReport at *
  grind

end Talmud.BaileeReliance
