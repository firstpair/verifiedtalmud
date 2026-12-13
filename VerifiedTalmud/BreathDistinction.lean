import VerifiedTalmud.Catalog

namespace Talmud.BreathDistinction
open Catalog
set_option autoImplicit false

def substitute (p : Person) (c s u : Prop) := p=«abaye» ∧ ((u → (c ↔ s)))

theorem asymmetry (s u : Prop) (x : substitute «abaye» True s u) (h : ¬s) : ¬u ∧ ¬substitute «abaye» True s True := by
  unfold substitute at *
  grind

theorem limit (c s : Prop) : (substitute «abaye» c s True ∧ substitute «abaye» c s False) ↔ (c ↔ s) := by
  unfold substitute at *
  grind

end Talmud.BreathDistinction
