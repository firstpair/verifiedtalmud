import VerifiedTalmud.Catalog

namespace Talmud.CourtArrivalTiming
open Catalog
set_option autoImplicit false

def proposal (p : Person) (r a d : Nat) := p=«rav-huna» ∧ (r≤a ∧ d=a)

theorem delay (r a d t : Nat) (x : proposal «rav-huna» r a d) (y : a≤t) : d≤t ∧ d-r≤t-r := by
  unfold proposal at *
  grind

theorem window (r a d t : Nat) (x : proposal «rav-huna» r a d) (y : r≤t) (z : t<d) : r<a ∧ t<a ∧ 1≤d-r := by
  unfold proposal at *
  grind

end Talmud.CourtArrivalTiming
