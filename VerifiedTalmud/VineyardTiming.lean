import VerifiedTalmud.Catalog

namespace Talmud.VineyardTiming
open Catalog
set_option autoImplicit false

def complete (p : Person) (r : Prop) (d : Nat) := p=«ulla» ∧ (r → 3≤d)

theorem gap (d : Nat) : complete «ulla» False d ∧ ¬complete «ulla» True d ↔ d<3 := by
  unfold complete at *
  grind

theorem wait (d k : Nat) : complete «ulla» True (d+k) ↔ 3-d≤k := by
  unfold complete at *
  grind

end Talmud.VineyardTiming
