import VerifiedTalmud.Catalog

namespace Talmud.UprightLadderDifference
open Catalog

/- SOURCE: Eruvin 78a:13–16.
MODELING: Take the two statements of a handbreadth count plus a little as strict lower bounds, in arbitrary positive subdivisions. Compare the upright allowance with Abaye's length requirement on these numbers alone. -/

def abayeRule (p : Person) (unit : Nat) (height : Nat) := p=abaye ∧ 11*unit<height

def upright (p : Person) (unit : Nat) (height : Nat) := p=«rav-huna-b-r-yehoshua» ∧ 7*unit<height

theorem distinctiveRange (unit : Nat) (height : Nat) : upright «rav-huna-b-r-yehoshua» unit height ∧ ¬abayeRule abaye unit height ↔ 7*unit<height ∧ height≤11*unit := by
  unfold abayeRule upright at *
  grind

theorem shiftBetweenTests (unit : Nat) (height : Nat) : upright «rav-huna-b-r-yehoshua» unit height ↔ abayeRule abaye unit (height+4*unit) := by
  unfold abayeRule upright at *
  grind

end Talmud.UprightLadderDifference
