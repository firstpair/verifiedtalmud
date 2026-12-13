import VerifiedTalmud.Catalog

namespace Talmud.PublicCosts
open Catalog
set_option autoImplicit false

def fund (p : Person) (r b s : Nat) := p=«rabbi-yirmeyah» ∧ (r+b≤s)

theorem balance (r b s : Nat) (x : fund «rabbi-yirmeyah» r b s) (k : Nat) : fund «rabbi-yirmeyah» r (b+k) s ↔ k≤s-r-b := by
  unfold fund at *
  grind

theorem shortfall (r b s : Nat) (x : r≤s) (y : b≤s) : ¬fund «rabbi-yirmeyah» r b s ↔ s-r<b ∧ s-b<r := by
  unfold fund at *
  grind

end Talmud.PublicCosts
