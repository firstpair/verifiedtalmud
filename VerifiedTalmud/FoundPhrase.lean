import VerifiedTalmud.Catalog

namespace Talmud.FoundPhrase
open Catalog
set_option autoImplicit false

def found (p : Person) (f r : Prop) := p=«abaye» ∧ (f ∧ r)

theorem specific (f r : Prop) : (r ∧ ¬found «abaye» f r) ↔ r ∧ ¬f := by
  unfold found at *
  grind

theorem teaching (f r : Prop) (x : found «abaye» f r) : ¬found «abaye» False r ∧ ¬found «abaye» f False ∧ (r ↔ f) := by
  unfold found at *
  grind

end Talmud.FoundPhrase
