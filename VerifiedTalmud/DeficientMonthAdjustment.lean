import VerifiedTalmud.Catalog

namespace Talmud.DeficientMonthAdjustment
open Catalog

/- SOURCE: Shabbat 87b:7.
MODELING: Use the passage's seven deficient months reconstruction for Yose in a twelve-month year. Take lengths twenty-nine and thirty days as in the explanation and compare with the cited four-day weekday shift. -/

def yearRule (shortMonths : Nat) (fullMonths : Nat) (days : Nat) := shortMonths+fullMonths=12 ∧ days=29*shortMonths+30*fullMonths

def adjusted (p : Person) (shortMonths : Nat) := p=«rabbi-yose-b-chalafta» ∧ shortMonths=7

theorem weekdayDiscrepancy (shortMonths : Nat) (fullMonths : Nat) (days : Nat) : yearRule shortMonths fullMonths days → adjusted «rabbi-yose-b-chalafta» shortMonths → days=50*7+3 ∧ days+1=354 := by
  unfold yearRule adjusted at *
  grind

theorem reverseCount (shortMonths : Nat) (fullMonths : Nat) (days : Nat) : yearRule shortMonths fullMonths days → (days=50*7+4 ↔ shortMonths=6) := by
  unfold yearRule at *
  grind

end Talmud.DeficientMonthAdjustment
