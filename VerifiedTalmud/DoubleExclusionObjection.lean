import VerifiedTalmud.Catalog

namespace Talmud.DoubleExclusionObjection
open Catalog
set_option autoImplicit false

def symmetry (p : Person) (m w a b : Prop) := p=«abaye» ∧ ((a ↔ m ∧ ¬w) ∧ (b ↔ w ∧ ¬m))

theorem collapse (m w a b : Prop) (x : symmetry «abaye» m w a b) : (¬a ∧ ¬b) ↔ (m ↔ w) := by
  unfold symmetry at *
  grind

theorem reversal (a b : Prop) (x : symmetry «abaye» True False a b) : a ∧ ¬b ∧ ¬symmetry «abaye» True True a b := by
  unfold symmetry at *
  grind

end Talmud.DoubleExclusionObjection
