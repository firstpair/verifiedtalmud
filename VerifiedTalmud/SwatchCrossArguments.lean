import VerifiedTalmud.Catalog

namespace Talmud.SwatchCrossArguments
open Catalog
set_option autoImplicit false

def analogy (p : Person) (w l f t : Prop) := p=«abaye» ∧ ((w → ¬f) ∧ (l → ¬t))

theorem both (w l f t : Prop) (x : analogy «abaye» w l f t) (h : w ∧ l) : ¬f ∧ ¬t := by
  unfold analogy at *
  grind

theorem independent (w l : Prop) : (analogy «abaye» w l True False ∨ analogy «abaye» w l False True) ↔ ¬(w ∧ l) := by
  unfold analogy at *
  grind

end Talmud.SwatchCrossArguments
