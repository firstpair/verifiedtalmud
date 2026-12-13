import VerifiedTalmud.Catalog

namespace Talmud.SameDayCivilVerdict
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 4:6:1.
MODELING: Encode the two distinct timing regimes in the Mishnah. Availability of the next day concerns scheduling before an outcome is known. -/

def valid (startDay : Nat) (endDay : Nat) (civil : Prop) (favorable : Prop) := ((civil ∨ favorable) ∧ endDay=startDay) ∨ (¬civil ∧ ¬favorable ∧ endDay=startDay+1)

theorem outcomeIndependence (startDay : Nat) (endDay : Nat) (civil : Prop) : valid startDay endDay civil True ∧ valid startDay endDay civil False ↔ civil ∧ endDay=startDay := by
  unfold valid at *
  grind

theorem eveRestriction (startDay : Nat) (endDay : Nat) (civil : Prop) (favorable : Prop) : ¬civil → endDay≤startDay → valid startDay endDay civil favorable → favorable ∧ endDay=startDay := by
  unfold valid at *
  grind

end Talmud.SameDayCivilVerdict
