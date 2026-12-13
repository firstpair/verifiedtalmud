import VerifiedTalmud.Catalog

namespace Talmud.FourthYearOwnership
open Catalog

/- SOURCE: Jerusalem Talmud Peah 7:5:10.
MODELING: Follow the alignment with Rabbi Yehuda reported in Rabbi Yohanan's name. Count fruit treated as the owner's property in the two years. This does not address permitted use of the fruit. -/

def property (p : Person) (fourth : Nat) (fifth : Nat) (ownerTotal : Nat) := p=«rabbi-yehudah-b-ilai» ∧ ownerTotal=fourth+fifth

def fifthOnly (fifth : Nat) (ownerTotal : Nat) := ownerTotal=fifth

theorem identifyingContribution (fourth : Nat) (fifth : Nat) (ownerTotal : Nat) : property «rabbi-yehudah-b-ilai» fourth fifth ownerTotal → (fifthOnly fifth ownerTotal ↔ fourth=0) := by
  unfold property fifthOnly at *
  grind

theorem equalShares (fourth : Nat) (fifth : Nat) (ownerTotal : Nat) : property «rabbi-yehudah-b-ilai» fourth fifth ownerTotal → (ownerTotal=2*fifth ↔ fourth=fifth) := by
  unfold property at *
  grind

end Talmud.FourthYearOwnership
