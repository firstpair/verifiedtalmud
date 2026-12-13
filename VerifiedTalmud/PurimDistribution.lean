import VerifiedTalmud.Catalog

namespace Talmud.PurimDistribution
open Catalog
set_option autoImplicit false

def charity (p : Person) (a c t : Nat) := p=«rabbi-hananyah-b-teradyon» ∧ (t=a+c)

theorem personal (a c t : Nat) (x : charity «rabbi-hananyah-b-teradyon» a c t) : c<t ↔ 0<a := by
  unfold charity at *
  grind

theorem recover (a c t b : Nat) (x : charity «rabbi-hananyah-b-teradyon» a c t) (y : charity «rabbi-hananyah-b-teradyon» b c t) : a=b ∧ t-c=b := by
  unfold charity at *
  grind

end Talmud.PurimDistribution
