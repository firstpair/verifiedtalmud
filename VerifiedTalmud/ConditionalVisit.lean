import VerifiedTalmud.Catalog

namespace Talmud.ConditionalVisit
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 7:11:1–2.
MODELING: Isolate the Mishnah's before-Passover trigger and the later festival deadline. Do not harmonize the commentary’s after-Passover wording or reverse the direction of benefit. -/

def conditionalVisit (visit : Nat) (useTime : Nat) (passover : Nat) (festival : Nat) := visit<passover ∧ useTime<festival

theorem criterion (visit : Nat) (passover : Nat) (festival : Nat) : conditionalVisit visit passover passover festival ↔ visit<passover ∧ passover<festival := by
  unfold conditionalVisit at *
  grind

theorem consequence (visit : Nat) (useTime : Nat) (passover : Nat) (festival : Nat) (h : passover≤visit) : ¬conditionalVisit visit useTime passover festival := by
  unfold conditionalVisit at *
  grind

end Talmud.ConditionalVisit
