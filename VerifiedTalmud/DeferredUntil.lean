import VerifiedTalmud.Catalog

namespace Talmud.DeferredUntil
open Catalog

/- SOURCE: Sotah 48b:4–5.
MODELING: Test the response comparing the priestly condition to a distant future event. Available denotes present availability of the Urim and Tummim, not eventual restoration. -/

def untilRule (available : Prop) (permitted : Prop) := permitted → available

def cessation (available : Prop) (ceased : Prop) := ceased → ¬available

theorem indefiniteDeferral (available : Prop) (permitted : Prop) (ceased : Prop) : ceased → ¬available → (untilRule available permitted ∧ cessation available ceased ↔ ¬permitted) := by
  unfold untilRule cessation at *
  grind

theorem contraryEvidence (available : Prop) (permitted : Prop) (ceased : Prop) : untilRule available permitted → cessation available ceased → permitted → available ∧ ¬ceased := by
  unfold untilRule cessation at *
  grind

end Talmud.DeferredUntil
