import VerifiedTalmud.Catalog

namespace Talmud.TwentyFiveYearsSupport
open Catalog

/- SOURCE: Ketubot 104b:8–10.
MODELING: In the case heard by Rabbah bar Sheila count completed years within the twenty-five years of reported support. Use the explicit period, without inferring forfeiture of a claim or a court verdict. -/

def testimony (p : Person) (total : Nat) (elapsed : Nat) (remaining : Nat) := p=«rabba-bar-sheila» ∧ total=25 ∧ elapsed+remaining=total

theorem midpoint (total : Nat) (elapsed : Nat) (remaining : Nat) : testimony «rabba-bar-sheila» total elapsed remaining → (remaining<elapsed ↔ 13≤elapsed) := by
  unfold testimony at *
  grind

theorem finalRequest (total : Nat) (elapsed : Nat) (remaining : Nat) : testimony «rabba-bar-sheila» total elapsed remaining → 0<remaining → ∀ request, total≤request → elapsed+1≤request ∧ request-elapsed≥remaining := by
  unfold testimony at *
  grind

end Talmud.TwentyFiveYearsSupport
