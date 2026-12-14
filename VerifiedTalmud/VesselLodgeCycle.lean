import VerifiedTalmud.Catalog

namespace Talmud.VesselLodgeCycle
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 5:4:1.
MODELING: Model the stated thirty-day opening interval with a deposit after one opening through the next inclusive. -/

def cycle (opened : Nat) (deposit : Nat) (next : Nat) := next=opened+30 ∧ opened<deposit ∧ deposit≤next

theorem waitingBound (opened : Nat) (deposit : Nat) (next : Nat) : cycle opened deposit next → next-deposit≤29 ∧ (next-deposit=29 ↔ deposit=opened+1) := by
  unfold cycle at *
  grind

theorem comparingTwoDeposits (opened : Nat) (deposit : Nat) (next : Nat) : cycle opened deposit next → ∀ d : Nat, cycle opened d next → deposit≤d → next-deposit=(next-d)+(d-deposit) := by
  unfold cycle at *
  grind

end Talmud.VesselLodgeCycle
