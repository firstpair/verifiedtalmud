import VerifiedTalmud.Catalog

namespace Talmud.SynagoguePace
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:1:14.
MODELING: Interpret Huna’s contrast on the same route as taking less time on the way in. Use integral durations and omit time inside. -/

def pace (p : Person) (inbound : Nat) (outbound : Nat) (roundTrip : Nat) := p=«rav-huna» ∧ inbound<outbound ∧ roundTrip=inbound+outbound

theorem longerShare (inbound : Nat) (outbound : Nat) (roundTrip : Nat) : pace «rav-huna» inbound outbound roundTrip → 2*outbound>roundTrip ∧ 2*inbound<roundTrip := by
  unfold pace at *
  grind

theorem tightSplit (inbound : Nat) (outbound roundTrip half : Nat) : pace «rav-huna» inbound outbound roundTrip → roundTrip=2*half → outbound≥inbound+2 := by
  unfold pace at *
  grind

end Talmud.SynagoguePace
