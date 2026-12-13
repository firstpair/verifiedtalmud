import VerifiedTalmud.Catalog

namespace Talmud.RecurringWeekday
open Catalog

/- SOURCE: Nedarim 12a:5–7.
MODELING: Shmuel requires continued vows from the original occasion. Count relevant recurrences rather than choosing between weekday and anniversary readings. Assume each occurrence either covered or free. -/

def recurringWeekday (p : Person) (covered : Nat) (free : Nat) (total : Nat) := p=«shmuel-(amora)» ∧ (covered+free=total ∧ total=covered)

theorem criterion (covered : Nat) (free : Nat) (total : Nat) (h : recurringWeekday «shmuel-(amora)» covered free total) : free=0 := by
  unfold recurringWeekday at *
  grind

theorem consequence (covered : Nat) (free : Nat) (total : Nat) (h : recurringWeekday «shmuel-(amora)» covered free total) (newFree : Nat) : recurringWeekday «shmuel-(amora)» (covered+1) newFree (total+1) ↔ newFree=0 := by
  unfold recurringWeekday at *
  grind

end Talmud.RecurringWeekday
