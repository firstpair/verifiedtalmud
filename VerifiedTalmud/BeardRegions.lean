import VerifiedTalmud.Catalog

namespace Talmud.BeardRegions
open Catalog
set_option autoImplicit false

def regions (p : Person) (l r b t : Nat) := p=«rav-sheshet» ∧ (l=2 ∧ r=2 ∧ b=1 ∧ t=l+r+b)

theorem symmetry (l r b t : Nat) (x : regions «rav-sheshet» l r b t) : t=5 ∧ t-b=2*l ∧ t-b=2*r := by
  unfold regions at *
  grind

theorem parity (l r b t : Nat) (x : regions «rav-sheshet» l r b t) : ¬∃ n : Nat, t=n+n := by
  unfold regions at *
  grind

end Talmud.BeardRegions
