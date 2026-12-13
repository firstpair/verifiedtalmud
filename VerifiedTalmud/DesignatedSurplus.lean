import VerifiedTalmud.Catalog

namespace Talmud.DesignatedSurplus
open Catalog
set_option autoImplicit false

def heirs (p : Person) (c f h : Nat) := p=«abaye» ∧ (f≤c ∧ c=f+h)

theorem increase (c f h k : Nat) (a : heirs «abaye» c f h) : heirs «abaye» (c+k) f (h+k) := by
  unfold heirs at *
  grind

theorem variation (c f g h j : Nat) (a : heirs «abaye» c f h) (b : heirs «abaye» c g j) : h<j ↔ g<f := by
  unfold heirs at *
  grind

end Talmud.DesignatedSurplus
