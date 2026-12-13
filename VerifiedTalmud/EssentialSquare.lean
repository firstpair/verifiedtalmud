import VerifiedTalmud.Catalog

namespace Talmud.EssentialSquare
open Catalog

/- SOURCE: Zevachim 62a:8.
MODELING: Use Huna's discussion to distinguish essential features and squareness from exact prescribed dimensions. Compare positive horizontal measurements and hold height fixed. -/

def features (p : Person) (length : Nat) (width : Nat) (corners : Prop) (ramp : Prop) (base : Prop) := p=«rav-huna» ∧ corners ∧ ramp ∧ base ∧ 0<length ∧ length=width

def fixedSize (length : Nat) (width : Nat) (standard : Nat) := length=standard ∧ width=standard

theorem scalingContrast (length : Nat) (width : Nat) (standard : Nat) (corners : Prop) (ramp : Prop) (base : Prop) : features «rav-huna» length width corners ramp base → fixedSize length width standard → ∀ n : Nat, 0<n → features «rav-huna» (length+n) (width+n) corners ramp base ∧ ¬fixedSize (length+n) (width+n) standard := by
  unfold features fixedSize at *
  grind

theorem oneaxisChange (length : Nat) (width : Nat) (corners : Prop) (ramp : Prop) (base : Prop) : features «rav-huna» length width corners ramp base → ∀ n : Nat, 0<n → ¬features «rav-huna» (length+n) width corners ramp base := by
  unfold features at *
  grind

end Talmud.EssentialSquare
