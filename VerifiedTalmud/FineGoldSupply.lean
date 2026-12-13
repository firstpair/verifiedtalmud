import VerifiedTalmud.Catalog

namespace Talmud.FineGoldSupply
open Catalog
set_option autoImplicit false

def supply (p : Person) (r u : Nat) := p=«rabbi-sheila» ∧ (r+u=2 ∧ r=1)

theorem shortfall (r u n : Nat) (h : supply «rabbi-sheila» r u) (x : n>1) : u<n := by
  unfold supply at *
  grind

theorem global (r u n : Nat) (h : supply «rabbi-sheila» r u) (x : n>2) : n-u>r := by
  unfold supply at *
  grind

end Talmud.FineGoldSupply
