import VerifiedTalmud.Catalog

namespace Talmud.MajorityWithoutCertainty
open Catalog

/- SOURCE: Niddah 18b:1–3.
MODELING: Use the stated majority as a finite comparison, distinguishing it from unanimity or a membership claim about the unknown case. -/

def majority (typical : Nat) (other : Nat) (total : Nat) := other<typical ∧ total=typical+other

theorem strictHalf (typical : Nat) (other : Nat) (total : Nat) : majority typical other total → total<2*typical := by
  unfold majority at *
  grind

theorem compatibilityWithExceptions (other : Nat) : (∀ t n : Nat, majority t other n → 2*other+1≤n) ∧ majority (other+1) other (2*other+1) := by
  unfold majority at *
  grind

end Talmud.MajorityWithoutCertainty
