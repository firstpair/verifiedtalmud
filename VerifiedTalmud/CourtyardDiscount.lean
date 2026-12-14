import VerifiedTalmud.Catalog

namespace Talmud.CourtyardDiscount
open Catalog

/- SOURCE: Bava Metzia 64b:2.
MODELING: Use the two cases named in the Mishnah for the lender's use of the courtyard. Assume a positive comparison rent. Isolate the shortfall in common units. -/

def bar (rate : Nat) (paid : Nat) := paid=0 ∨ (0<paid ∧ paid<rate)

theorem singleCriterion (rate : Nat) (paid : Nat) : 0<rate → (bar rate paid ↔ 0<rate-paid) := by
  unfold bar at *
  grind

theorem closingTheGap (rate : Nat) (paid : Nat) : 0<rate → bar rate paid → ∀ extra : Nat, ¬bar rate (paid+extra) ↔ rate-paid≤extra := by
  unfold bar at *
  grind

end Talmud.CourtyardDiscount
