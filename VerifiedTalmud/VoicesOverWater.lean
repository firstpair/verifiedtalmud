import VerifiedTalmud.Catalog

namespace Talmud.VoicesOverWater
open Catalog
set_option autoImplicit false

def voices (p : Person) (a b : Nat) := p=«king-david» ∧ (a+b=7)

theorem balance (a b : Nat) (x : voices «king-david» a b) : b=7-a ∧ (a<b ↔ a≤3) := by
  unfold voices at *
  grind

theorem complete (a b k : Nat) (x : voices «king-david» a b) : (voices «king-david» (a+k) 0 ↔ k=b) ∧ ¬(a=b) := by
  unfold voices at *
  grind

end Talmud.VoicesOverWater
