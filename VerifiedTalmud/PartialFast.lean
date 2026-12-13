import VerifiedTalmud.Catalog

namespace Talmud.PartialFast
open Catalog
set_option autoImplicit false

def eve (p : Person) (h c : Prop) := p=«ravina-(i)» ∧ ((c ↔ h))

theorem contrast (f c : Prop) (x : eve «ravina-(i)» True f) (y : eve «ravina-(i)» False c) : f ∧ ¬c ∧ ¬(f → c) := by
  unfold eve at *
  grind

theorem matching (h c k d : Prop) (x : eve «ravina-(i)» h c) (y : eve «ravina-(i)» k d) : (c ↔ d) ↔ (h ↔ k) := by
  unfold eve at *
  grind

end Talmud.PartialFast
