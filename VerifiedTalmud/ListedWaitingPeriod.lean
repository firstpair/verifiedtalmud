import VerifiedTalmud.Catalog

namespace Talmud.ListedWaitingPeriod
open Catalog

/- SOURCE: Ketubot 60b:8–9.
MODELING: Count completed months in Meir's listed cases. Compare the waiting requirement only with Yose's immediate permission. -/

def waitRule (p : Person) (elapsed : Nat) := p=«rabbi-meir» ∧ 3≤elapsed

def immediate (p : Person) (elapsed : Nat) := p=«rabbi-yose-b-chalafta» ∧ elapsed≥0

theorem delayNeeded (elapsed : Nat) (extra : Nat) : immediate «rabbi-yose-b-chalafta» elapsed → (waitRule «rabbi-meir» (elapsed+extra) ↔ 3-elapsed≤extra) := by
  unfold waitRule immediate at *
  grind

theorem pointOfDisagreement (elapsed : Nat) : ¬(waitRule «rabbi-meir» elapsed ↔ immediate «rabbi-yose-b-chalafta» elapsed) ↔ elapsed<3 := by
  unfold waitRule immediate at *
  grind

end Talmud.ListedWaitingPeriod
