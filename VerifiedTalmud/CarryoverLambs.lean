import VerifiedTalmud.Catalog

namespace Talmud.CarryoverLambs
open Catalog

/- SOURCE: Bekhorot 59b:17.
MODELING: Rava's fifteen are all entered. Ten leave as a counted group, including its tithe. Model qualification of the next gathering by a ten-animal threshold, with no intervening changes. -/

def retained (p : Person) (carry : Nat) := p=rava ∧ 10+carry=15

def qualify (nextFlock : Nat) (carry : Nat) := nextFlock+carry≥10

theorem whenCarryoverChangesTheResult (nextFlock : Nat) (carry : Nat) : retained rava carry → (qualify nextFlock carry ∧ nextFlock<10 ↔ 5≤nextFlock ∧ nextFlock≤9) := by
  unfold retained qualify at *
  grind

theorem accountingThroughTwoGatherings (nextFlock : Nat) (carry : Nat) : retained rava carry → qualify nextFlock carry → nextFlock+carry-10=nextFlock-5 ∧ 15+nextFlock=20+(nextFlock-5) := by
  unfold retained qualify at *
  grind

end Talmud.CarryoverLambs
