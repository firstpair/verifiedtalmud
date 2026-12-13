import VerifiedTalmud.Catalog

namespace Talmud.TrellisRemainder
open Catalog
set_option autoImplicit false

def side (p : Person) (n r : Nat) := p=«shmuel-(amora)» ∧ (n=70 ∧ r=2)

theorem bounds (n r : Nat) (x : side «shmuel-(amora)» n r) : 210<3*n+r ∧ 3*n+r<213 := by
  unfold side at *
  grind

theorem perimeter (n r : Nat) (x : side «shmuel-(amora)» n r) : 4*(3*n+r)=3*282+2 := by
  unfold side at *
  grind

end Talmud.TrellisRemainder
