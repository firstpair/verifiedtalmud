import VerifiedTalmud.Catalog

namespace Talmud.HeaveMajorityAndRatio
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 5:1:14.
MODELING: Use one positive seah in arbitrary subdivisions. For mixable substances the baraita follows a majority. Compare to the less-than-one-hundred range for material that does not blend. Do not classify a tie. -/

def mixed (measure : Nat) (ordinary : Nat) := measure<ordinary

def shortfall (measure : Nat) (ordinary : Nat) := ordinary<100*measure

def inventory (measure : Nat) (ordinary : Nat) (total : Nat) := 0<measure ∧ total=ordinary+measure

theorem twoTestsPartCompany (measure : Nat) (ordinary : Nat) (total : Nat) : inventory measure ordinary total → (mixed measure ordinary ∧ shortfall measure ordinary ↔ 2*measure<total ∧ total<101*measure) := by
  unfold mixed shortfall inventory at *
  grind

theorem thresholdCase (measure : Nat) (ordinary : Nat) (total : Nat) : inventory measure ordinary total → ordinary=100*measure → mixed measure ordinary ∧ ¬shortfall measure ordinary ∧ total=101*measure := by
  unfold mixed shortfall inventory at *
  grind

end Talmud.HeaveMajorityAndRatio
