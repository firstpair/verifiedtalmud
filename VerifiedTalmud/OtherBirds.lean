import VerifiedTalmud.Catalog

namespace Talmud.OtherBirds
open Catalog

/- SOURCE: Chullin 53a:4–5.
MODELING: Test the two anonymous limits on the category reported by Rav Hillel to Ashi. Use ordinal size classes and restrict to birds other than the hawk. -/

def narrow (p : Person) (bird : Nat) (prey : Nat) := p=«rav-hillel» ∧ prey<bird

def broad (p : Person) (bird : Nat) (prey : Nat) := p=«rav-hillel» ∧ prey≤bird

theorem equalSize (bird : Nat) (prey : Nat) : broad «rav-hillel» bird prey ∧ ¬narrow «rav-hillel» bird prey ↔ prey=bird := by
  unfold narrow broad at *
  grind

theorem shiftBetweenReadings (bird : Nat) (prey : Nat) : narrow «rav-hillel» (bird+1) prey ↔ broad «rav-hillel» bird prey := by
  unfold narrow broad at *
  grind

end Talmud.OtherBirds
