import VerifiedTalmud.Catalog

namespace Talmud.DepressionPlanting
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 3:1:5.
MODELING: Count the three specified planting positions in the one-handbreadth depression under Lakish’s outward-leaning qualification. Each site takes at most one of the three. -/

def layout (p : Person) (leftSide : Nat) (rightSide : Nat) (middle : Nat) := p=«rabbi-shimon-b-lakish» ∧ leftSide≤1 ∧ rightSide≤1 ∧ middle≤1 ∧ leftSide+rightSide+middle=3

theorem centralNecessity (leftSide : Nat) (rightSide : Nat) (middle : Nat) : layout «rabbi-shimon-b-lakish» leftSide rightSide middle → middle=1 ∧ leftSide+rightSide=2 := by
  unfold layout at *
  grind

theorem noAsymmetry (leftSide : Nat) (rightSide : Nat) (middle : Nat) : layout «rabbi-shimon-b-lakish» leftSide rightSide middle → leftSide=rightSide ∧ rightSide=1 := by
  unfold layout at *
  grind

end Talmud.DepressionPlanting
