import VerifiedTalmud.Catalog

namespace Talmud.ContractWitness
open Catalog
set_option autoImplicit false

def claim (p : Person) (n d r : Nat) := p=«rabbi-yirmeyah» ∧ (d+r=n)

theorem payment (n d r : Nat) (x : claim «rabbi-yirmeyah» n d r) (h : 0<d) : r<n ∧ r+d=n ∧ ¬(r=n) := by
  unfold claim at *
  grind

theorem conflict (n d r : Nat) (x : claim «rabbi-yirmeyah» n d r) : (claim «rabbi-yirmeyah» r d r ↔ d=0) ∧ (n=r ↔ d=0) := by
  unfold claim at *
  grind

end Talmud.ContractWitness
