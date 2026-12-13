import VerifiedTalmud.Catalog

namespace Talmud.OverturningDurations
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:5:26.
MODELING: Encode the opening durations as a six-day Friday baseline with a one-day twilight reduction followed in that sequence by up to two festival reductions. Do not merge the later personal reports. -/

def timeline (days : Nat) (lost : Nat) (festivals : Nat) (late : Prop) := festivals≤2 ∧ (festivals>0 → late) ∧ (late → lost=festivals+1) ∧ (¬late → lost=0) ∧ days+lost=6

theorem minimumDuration (days : Nat) (lost : Nat) (festivals : Nat) (late : Prop) : timeline days lost festivals late → days≥3 ∧ (days=3 ↔ festivals=2) := by
  unfold timeline at *
  by_cases late <;> grind

theorem twilightOnly (days : Nat) (lost : Nat) (festivals : Nat) (late : Prop) : timeline days lost festivals late → (days=5 ↔ late ∧ festivals=0) := by
  unfold timeline at *
  by_cases late <;> grind

end Talmud.OverturningDurations
