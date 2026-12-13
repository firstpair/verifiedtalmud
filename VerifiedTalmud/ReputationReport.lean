import VerifiedTalmud.Catalog

namespace Talmud.ReputationReport
open Catalog
set_option autoImplicit false

def document (p : Person) (r w f : Prop) := p=«rav-pappa» ∧ ((r ∧ ¬w → ¬f) ∧ (w → f))

theorem evidence (r w f : Prop) (x : document «rav-pappa» r w f) (h : r) : (f ↔ w) ∧ (¬f → ¬w) := by
  unfold document at *
  grind

theorem strength (r w f : Prop) (x : document «rav-pappa» r w f) : (f ∧ ¬w → ¬r) ∧ document «rav-pappa» False True True := by
  unfold document at *
  grind

end Talmud.ReputationReport
