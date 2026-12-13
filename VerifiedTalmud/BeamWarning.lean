import VerifiedTalmud.Catalog

namespace Talmud.BeamWarning
open Catalog
set_option autoImplicit false

def obstruction (p : Person) (f s w : Prop) := p=«rav» ∧ (f ∨ s) ∧ ¬w

theorem reply (f s w : Prop) : obstruction «rav» f s w ∧ ¬obstruction «rav» f False w ↔ ¬f ∧ s ∧ ¬w := by
  unfold obstruction at *
  grind

theorem warning (f s : Prop) (h : s) : obstruction «rav» f s False ∧ ¬obstruction «rav» f s True := by
  unfold obstruction at *
  grind

end Talmud.BeamWarning
