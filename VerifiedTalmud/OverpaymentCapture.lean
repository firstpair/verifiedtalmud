import VerifiedTalmud.Catalog

namespace Talmud.OverpaymentCapture
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 4:2:4.
MODELING: Johanan contrasts capture of all with less than all on overpayment. Do not assume the exact captured tithe amount or resolve a disclaimer. -/

def contrast (p : Person) (price : Nat) (paid : Nat) (temple : Nat) (tithe : Nat) := p=«rabbi-yochanan-b-napacha» ∧ price<paid ∧ temple=paid ∧ tithe<paid

theorem uncapturedMargin (price : Nat) (paid : Nat) (temple : Nat) (tithe : Nat) : contrast «rabbi-yochanan-b-napacha» price paid temple tithe → tithe<temple ∧ temple-tithe=paid-tithe := by
  unfold contrast at *
  grind

theorem minimumAssumption (price : Nat) (paid : Nat) (temple : Nat) (tithe : Nat) : contrast «rabbi-yochanan-b-napacha» price paid temple tithe → price≤tithe → paid=price+1 → tithe=price ∧ temple=tithe+1 := by
  unfold contrast at *
  grind

end Talmud.OverpaymentCapture
