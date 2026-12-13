import VerifiedTalmud.Catalog

namespace Talmud.GardenCalendar
open Catalog

/- SOURCE: Moed Katan 3b:7–12.
MODELING: Assume the proposed stipulation allowing repeal of the added calendar periods. Count whole days remaining through the year end, numbered from one. Retain the traditional thirty-day restriction on this resolution. -/

def barred (court : Person) (extended remaining : Nat) (repealed : Prop) :=
 court=«rabban-gamliel» ∧ (remaining≤30 ∨ (¬repealed ∧ remaining≤extended))

theorem change (e n : Nat) : barred «rabban-gamliel» e n False ∧ ¬barred «rabban-gamliel» e n True ↔ 30<n ∧ n≤e := by
  unfold barred at *
  grind

theorem same (e f n : Nat) : barred «rabban-gamliel» e n True ↔ barred «rabban-gamliel» f n True := by
  unfold barred at *
  grind

end Talmud.GardenCalendar
