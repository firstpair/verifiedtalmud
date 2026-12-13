import VerifiedTalmud.Catalog

namespace Talmud.DateSequence
open Catalog
set_option autoImplicit false

def dates (p : Person) (b d h : Prop) := p=«abaye» ∧ ((h ↔ ¬b) ∧ (b → d))

theorem afterBread (b d h : Prop) (x : dates «abaye» b d h) (q : ¬d) : h ∧ ¬b := by
  unfold dates at *
  grind

theorem compatible (d h : Prop) : (dates «abaye» False d h ∧ ¬dates «abaye» True d h) ↔ h := by
  unfold dates at *
  grind

end Talmud.DateSequence
