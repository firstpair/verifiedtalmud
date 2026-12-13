import VerifiedTalmud.Catalog

namespace Talmud.CarriedImages
open Catalog
set_option autoImplicit false

def reports (p : Person) (b s u : Prop) := p=«king-david» ∧ (b ∧ s ∧ (u → ¬(b ∧ s)))

theorem inconsistent (b s : Prop) (x : reports «king-david» b s True) : False := by
  unfold reports at *
  grind

theorem condition (u : Prop) : reports «king-david» True True u ↔ ¬u := by
  unfold reports at *
  grind

end Talmud.CarriedImages
