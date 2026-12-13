import VerifiedTalmud.Catalog

namespace Talmud.GarlicPairs
open Catalog
set_option autoImplicit false

def group (p : Person) (g d : Nat) := p=«rabbi-akiva» ∧ (g+d>0)

theorem substitute (g d : Nat) (x : group «rabbi-akiva» g d) (k : Nat) (y : k≤d) : group «rabbi-akiva» (g+k) (d-k) ∧ g+k+(d-k)=g+d := by
  unfold group at *
  grind

theorem mixed (g d : Nat) : (group «rabbi-akiva» g d ∧ g<g+d ∧ d<g+d) ↔ 0<g ∧ 0<d := by
  unfold group at *
  grind

end Talmud.GarlicPairs
