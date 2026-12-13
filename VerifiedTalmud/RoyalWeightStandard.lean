import VerifiedTalmud.Catalog

namespace Talmud.RoyalWeightStandard
open Catalog

/- SOURCE: Sotah 10b:13.
MODELING: Scale the stated two hundred shekels of Absalom's hair by an unspecified positive royal unit. A second unit is introduced to test why identifying the standard matters. -/

def weighing (p : Person) (units : Nat) (standard : Nat) (mass : Nat) := p=«absalom» ∧ units=200 ∧ 0<standard ∧ mass=200*standard

theorem agreementOfStandards (units : Nat) (standard : Nat) (mass : Nat) (other : Nat) : weighing «absalom» units standard mass → (mass=200*other ↔ other=standard) := by
  unfold weighing at *
  grind

theorem unitErrorAmplified (units : Nat) (standard : Nat) (mass : Nat) (other : Nat) : weighing «absalom» units standard mass → standard<other → mass+units≤200*other ∧ 200*other-mass=200*(other-standard) := by
  unfold weighing at *
  grind

end Talmud.RoyalWeightStandard
