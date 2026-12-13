import VerifiedTalmud.Catalog

namespace Talmud.CombiningMinorities
open Catalog

/- SOURCE: Horayot 3a:17–18.
MODELING: Compare aggregating two disjoint minorities under a common subject with treating separate rulings independently. Majority means strictly more than half. No choice among the open alternatives follows. -/

def minor (a : Nat) (b : Nat) (total : Nat) := 2*a<total ∧ 2*b<total ∧ a+b≤total

def together (a : Nat) (b : Nat) (total : Nat) := total<2*(a+b)

theorem secondGroupNeeded (a : Nat) (b : Nat) (total : Nat) : minor a b total → (together a b total ↔ total-2*a<2*b) := by
  unfold minor together at *
  grind

theorem smallPopulationObstruction (a : Nat) (b : Nat) (total : Nat) : minor a b total → together a b total → 3≤total := by
  unfold minor together at *
  grind

end Talmud.CombiningMinorities
