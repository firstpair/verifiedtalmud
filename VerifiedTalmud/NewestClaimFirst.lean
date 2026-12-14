import VerifiedTalmud.Catalog

namespace Talmud.NewestClaimFirst
open Catalog

/- SOURCE: Bava Kamma 36a:9.
MODELING: Apply Meir's residual method to the last two awards. Use assessed entitlements in money units and cap payment by the remaining fund. -/

def allocation (p : Person) (pool : Nat) (newest : Nat) (prior : Nat) (paid : Nat) := p=«rabbi-meir» ∧ paid=min prior (pool-newest)

theorem olderRecovery (pool : Nat) (newest : Nat) (prior : Nat) (paid : Nat) : allocation «rabbi-meir» pool newest prior paid → (0<paid ↔ 0<prior ∧ newest<pool) := by
  unfold allocation at *
  grind

theorem fullCoverage (pool : Nat) (newest : Nat) (prior : Nat) (paid : Nat) : allocation «rabbi-meir» pool newest prior paid → 0<prior → (paid=prior ↔ newest+prior≤pool) := by
  unfold allocation at *
  grind

end Talmud.NewestClaimFirst
