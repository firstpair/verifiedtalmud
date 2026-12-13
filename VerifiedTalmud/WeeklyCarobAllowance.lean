import VerifiedTalmud.Catalog

namespace Talmud.WeeklyCarobAllowance
open Catalog

/- SOURCE: Berakhot 17b:3.
MODELING: Use the weekly kav described as sufficient in Rav's report. Model stock needed to allocate precisely one each week, without treating the account as a minimum nutritional requirement. -/

def covers (p : Person) (weeks : Nat) (kavUnits : Nat) (stock : Nat) := p=rav ∧ weeks*kavUnits≤stock

def nextWeek (weeks kavUnits stock : Nat) := weeks*kavUnits+kavUnits≤stock

theorem remainingStock (weeks : Nat) (kavUnits : Nat) (stock : Nat) : covers rav weeks kavUnits stock → (nextWeek weeks kavUnits stock ↔ kavUnits≤stock-weeks*kavUnits) := by
  unfold covers nextWeek at *
  grind

theorem additionalWeek (weeks : Nat) (kavUnits : Nat) (stock : Nat) : covers rav weeks kavUnits stock → covers rav (weeks+1) kavUnits (stock+kavUnits) := by
  unfold covers at *
  rw [Nat.add_mul, Nat.one_mul]
  grind

end Talmud.WeeklyCarobAllowance
