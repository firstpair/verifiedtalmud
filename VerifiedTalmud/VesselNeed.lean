import VerifiedTalmud.Catalog

namespace Talmud.VesselNeed
open Catalog
set_option autoImplicit false

def need (p : Person) (u s d : Prop) := p=«rabbi-nehemiyah» ∧ ((d ↔ u ∨ s))

theorem place (u s : Prop) : (need «rabbi-nehemiyah» u s True ∧ need «rabbi-nehemiyah» u False False) ↔ s ∧ ¬u := by
  unfold need at *
  grind

theorem consistent (u d : Prop) : (need «rabbi-nehemiyah» u True d ∧ need «rabbi-nehemiyah» u False d) ↔ u ∧ d := by
  unfold need at *
  grind

end Talmud.VesselNeed
