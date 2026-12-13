import VerifiedTalmud.Catalog

namespace Talmud.ExtentOfRelease
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 5:1:8.
MODELING: Represent the two open questions under Gamliel's view with an ordered measure of effect. Discharging all and discharging more are distinct thresholds. -/

def laterBill (p : Person) (acquired : Nat) (released : Nat) := p=«rabban-gamliel» ∧ released<acquired

def laterBetrothal (p : Person) (acquired : Nat) (released : Nat) := p=«rabban-gamliel» ∧ acquired<released

theorem intermediateCase (acquired : Nat) (released : Nat) : ¬laterBill «rabban-gamliel» acquired released ∧ ¬laterBetrothal «rabban-gamliel» acquired released ↔ acquired=released := by
  unfold laterBill laterBetrothal at *
  grind

theorem thresholdCrossing (acquired : Nat) (released : Nat) : laterBill «rabban-gamliel» acquired released → ¬laterBetrothal «rabban-gamliel» acquired (released+1) ∧ (¬laterBill «rabban-gamliel» acquired (released+1) ↔ acquired=released+1) := by
  unfold laterBill laterBetrothal at *
  grind

end Talmud.ExtentOfRelease
