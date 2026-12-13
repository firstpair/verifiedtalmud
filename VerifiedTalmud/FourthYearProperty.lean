import VerifiedTalmud.Catalog

namespace Talmud.FourthYearProperty
open Catalog
set_option autoImplicit false

def analogy (p : Person) (f y o : Prop) := p=«rabbi-yose-hagelili» ∧ ((f → y) ∧ (y ↔ o))

theorem transfer (f y o : Prop) (h : analogy «rabbi-yose-hagelili» f y o) (k : f) : y ∧ o := by
  unfold analogy at *
  grind

theorem failure (f y o : Prop) (h : analogy «rabbi-yose-hagelili» f y o) (k : ¬o) : ¬f ∧ ¬y := by
  unfold analogy at *
  grind

end Talmud.FourthYearProperty
