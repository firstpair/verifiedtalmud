import VerifiedTalmud.Catalog

namespace Talmud.FutureEligibility
open Catalog

/- SOURCE: Bava Metzia 16b:5–6.
MODELING: Test the deferred betrothal under Rabbi Meir for an eligibility change completed by the proposed effective time, versus requiring eligibility at declaration. Assume the condition is the sole obstacle. -/

def later (p : Person) (change : Nat) (effect : Nat) := p=«rabbi-meir» ∧ change≤effect

def immediate (declaration : Nat) (change : Nat) := change≤declaration

theorem deferredGap (declaration : Nat) (change : Nat) (effect : Nat) : declaration≤effect → (¬(later «rabbi-meir» change effect ↔ immediate declaration change) ↔ declaration<change ∧ change≤effect) := by
  unfold later immediate at *
  grind

theorem noRetroactiveDifference (declaration : Nat) (change : Nat) (effect : Nat) : immediate declaration change → declaration≤effect → later «rabbi-meir» change effect := by
  unfold later immediate at *
  grind

end Talmud.FutureEligibility
