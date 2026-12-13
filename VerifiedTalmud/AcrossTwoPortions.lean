import VerifiedTalmud.Catalog

namespace Talmud.AcrossTwoPortions
open Catalog

/- SOURCE: Sotah 13b:20–23.
MODELING: Model Rabbi Yehuda's four mil between Moses' death and burial locations as a direct span divided at any intermediate point. The units per mil are arbitrary and positive. This is a distance argument within the exposition, not a reconstruction of geography or agency. -/

def spanRecord (p : Person) (unit : Nat) (firstLeg : Nat) (lastLeg : Nat) := p=«rabbi-yehudah-b-ilai» ∧ unit>0 ∧ firstLeg+lastLeg=4*unit

theorem longerSegment (unit : Nat) (firstLeg : Nat) (lastLeg : Nat) : spanRecord «rabbi-yehudah-b-ilai» unit firstLeg lastLeg → (2*unit≤firstLeg ∨ 2*unit≤lastLeg) ∧ (firstLeg≠lastLeg → 2*unit<firstLeg ∨ 2*unit<lastLeg) := by
  unfold spanRecord at *
  grind

theorem forcedDisplacement (unit : Nat) (firstLeg : Nat) (lastLeg : Nat) : spanRecord «rabbi-yehudah-b-ilai» unit firstLeg lastLeg → firstLeg<unit → 3*unit<lastLeg ∧ firstLeg<lastLeg := by
  unfold spanRecord at *
  grind

end Talmud.AcrossTwoPortions
