import VerifiedTalmud.Catalog

namespace Talmud.SelaValuation
open Catalog
set_option autoImplicit false

def restitution (b f w : Nat) := (b=4*f ∧ w=b+f)

theorem fifth (b f w : Nat) (x : restitution b f w) : w=5*f ∧ w-b=f := by
  unfold restitution at *
  grind

theorem mixed (f g w t : Nat) (x : restitution 8 f w) (y : restitution 4 g t) : w=10 ∧ t=5 ∧ f=2*g := by
  unfold restitution at *
  grind

end Talmud.SelaValuation
