import VerifiedTalmud.Catalog

namespace Talmud.MidnightAdvice
open Catalog

/- SOURCE: Berakhot 9a:6–8.
MODELING: Gamliel’s explanation to his sons distinguishes the recommended deadline from remaining time. Use half-open windows for comparison. -/

def advice (midnight : Nat) (current : Nat) := current<midnight

def stillDue (p : Person) (dawn : Nat) (current : Nat) := p=«rabban-gamliel» ∧ current<dawn

theorem residualWindow (midnight : Nat) (dawn : Nat) (current : Nat) : stillDue «rabban-gamliel» dawn current ∧ ¬advice midnight current ↔ midnight≤current ∧ current<dawn := by
  unfold advice stillDue at *
  grind

theorem shortfall (dawn : Nat) (current : Nat) : stillDue «rabban-gamliel» dawn current → ¬stillDue «rabban-gamliel» dawn (current+(dawn-current)) := by
  unfold stillDue at *
  grind

end Talmud.MidnightAdvice
