import VerifiedTalmud.Catalog

namespace Talmud.OrderOfDeaths
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 7:7:8.
MODELING: Rav’s already-incurred oath obstacle. Track only whether the debtor died first. Leave simultaneous death unresolved. -/

def bar (p : Person) (debtor : Nat) (creditor : Nat) := p=rav ∧ debtor<creditor

theorem timingShift (debtor : Nat) (creditor : Nat) (delay : Nat) : bar rav debtor creditor → (¬bar rav (debtor+delay) creditor ↔ creditor-debtor≤delay) := by
  unfold bar at *
  grind

theorem commonDelay (debtor : Nat) (creditor : Nat) (delay : Nat) : bar rav (debtor+delay) (creditor+delay) ↔ bar rav debtor creditor := by
  unfold bar at *
  grind

end Talmud.OrderOfDeaths
