import VerifiedTalmud.Catalog

namespace Talmud.RemainingWages
open Catalog

/- SOURCE: Bava Metzia 76b:5–7.
MODELING: Scale the half-completed contract to a total of twice the original half wage. Restrict replacement cost to the interval from that half wage to the full price. Dosa denotes the unqualified speaker here. -/

def wage (p : Option Person) (half finish : Nat) :=
  if p=some «rabbi-dosa» then 2*half-finish else half

theorem difference (a b : Nat) (lo : a≤b) (hi : b≤2*a) : wage none a b - wage (some «rabbi-dosa») a b = b-a := by
  simp [wage]; omega

theorem budget (a b : Nat) (hi : b≤2*a) : wage (some «rabbi-dosa») a b + b = 2*a ∧ (wage none a b + b > 2*a ↔ a<b) := by
  simp [wage]; omega

theorem exampleWage : wage none 4 6 = 4 ∧ wage (some «rabbi-dosa») 4 6 = 2 := by
  unfold wage; decide

end Talmud.RemainingWages
