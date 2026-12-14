import VerifiedTalmud.Catalog

namespace Talmud.ImportedRepayment
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 6:3:3.
MODELING: Model only the historical alternative to the inference excluding imported produce. Assume import becomes available at Rabbi’s permission and that repayment requires both import and eligibility. -/

def available (p : Person) (date : Nat) (change : Nat) (permitted : Prop) := p=rabi ∧ change≤date ∧ permitted

theorem prechangeEvidence (date : Nat) (change : Nat) : date<change → ¬available rabi date change True ∧ ¬available rabi date change False := by
  unfold available at *
  grind

theorem timingTest (date : Nat) (change : Nat) (permitted : Prop) : ¬(available rabi date change permitted ↔ available rabi date change (¬permitted)) ↔ change≤date := by
  unfold available at *
  grind

end Talmud.ImportedRepayment
