import VerifiedTalmud.Catalog

namespace Talmud.BlemishAnalogy
open Catalog
set_option autoImplicit false

def analogy (p : Person) (f s : Prop) := p=«rav-pappa» ∧ ¬f → ¬s

theorem counter (f s : Prop) : ¬analogy «rav-pappa» f s ↔ ¬f ∧ s := by
  unfold analogy at *
  grind

theorem kind (f k s : Prop) (a : ¬analogy «rav-pappa» f s) : analogy «rav-pappa» (f ∨ k) s ↔ k := by
  unfold analogy at *
  grind

end Talmud.BlemishAnalogy
