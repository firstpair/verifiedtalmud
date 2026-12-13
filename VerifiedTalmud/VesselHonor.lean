import VerifiedTalmud.Catalog

namespace Talmud.VesselHonor
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:3:1.
MODELING: Compare the initial disposal requirement for the listed images with Rabban Simeon ben Gamliel’s distinction. Assume each vessel belongs to just one class. -/

def allVessels (honored : Nat) (ordinary : Nat) (barred : Nat) := barred=honored+ordinary

def selective (p : Person) (honored : Nat) (barred : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ barred=honored

theorem commonTally (honored : Nat) (ordinary : Nat) (barred : Nat) : allVessels honored ordinary barred ∧ selective «rabban-shimon-b-gamliel-(ii)» honored barred ↔ ordinary=0 ∧ barred=honored := by
  unfold allVessels selective at *
  grind

theorem freedMajority (honored : Nat) (ordinary : Nat) (barred : Nat) : selective «rabban-shimon-b-gamliel-(ii)» honored barred → (honored+ordinary-barred>barred ↔ ordinary>honored) := by
  unfold selective at *
  grind

end Talmud.VesselHonor
