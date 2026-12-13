import VerifiedTalmud.Catalog

namespace Talmud.RecentMemorial
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 1:5:5.
MODELING: Use one-based days and take within thirty to include the thirtieth. The named acts are mention among others and separate eulogy. Model the old-case bar on either form. -/

def bar (days : Nat) (mention : Prop) (alone : Prop) := 30<days ∧ (mention ∨ alone)

theorem crossingTheBoundary (days : Nat) (wait : Nat) (mention : Prop) (alone : Prop) : ¬bar days mention alone → (bar (days+wait) mention alone ↔ (mention ∨ alone) ∧ wait>30-days) := by
  unfold bar at *
  grind

theorem alternativeForms (days : Nat) : days>30 → bar days True False ∧ bar days False True ∧ ¬bar days False False := by
  unfold bar at *
  grind

end Talmud.RecentMemorial
