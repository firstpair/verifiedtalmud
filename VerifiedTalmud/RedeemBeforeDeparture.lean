import VerifiedTalmud.Catalog

namespace Talmud.RedeemBeforeDeparture
open Catalog
set_option autoImplicit false

def vow (p : Person) (a r d : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (a≤r ∧ r≤d)

theorem wait (a r d : Nat) (x : vow «rabbi-yehoshua-b-hananyah» a r d) : (d=a ↔ r=a ∧ d=r) ∧ d-a=(d-r)+(r-a) := by
  unfold vow at *
  grind

theorem cost (a r d k : Nat) (x : vow «rabbi-yehoshua-b-hananyah» a r d) (h : a+k≤r) : a+k≤d ∧ (d=a+k → r=d) := by
  unfold vow at *
  grind

end Talmud.RedeemBeforeDeparture
