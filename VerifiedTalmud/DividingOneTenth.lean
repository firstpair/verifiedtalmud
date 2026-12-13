import VerifiedTalmud.Catalog

namespace Talmud.DividingOneTenth
open Catalog

/- SOURCE: Menachot 87b:6–8.
MODELING: Use Sheshet's distinction between initial measurement and later division. Measure is the calibrated half-tenth vessel in integer ticks. -/

def division (p : Person) (whole : Nat) (first : Nat) (second : Nat) (measure : Nat) := p=«rav-sheshet» ∧ whole=2*measure ∧ first=measure ∧ first+second=whole

theorem balancedResidue (whole : Nat) (first : Nat) (second : Nat) (measure : Nat) : division «rav-sheshet» whole first second measure → first=second ∧ 2*second=whole := by
  unfold division at *
  grind

theorem uniqueCalibration (whole : Nat) (first : Nat) (second : Nat) (measure : Nat) : division «rav-sheshet» whole first second measure → ∀ a b m : Nat, division «rav-sheshet» whole a b m → m=measure ∧ a=first ∧ b=second := by
  unfold division at *
  grind

end Talmud.DividingOneTenth
