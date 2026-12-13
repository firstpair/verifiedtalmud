import VerifiedTalmud.Catalog

namespace Talmud.EnclosedGrain
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:8:3.
MODELING: First restriction behind Zeira’s question, counting enclosing sides among four. Limit denotes one bet rova in the chosen units. No decision on the valley. -/

def testCase (p : Person) (sides : Nat) (area : Nat) (limit : Nat) := p=«rav-zera» ∧ sides<4 ∧ area≥limit

theorem enlargementLimit (sides : Nat) (area : Nat) (added : Nat) (limit : Nat) : sides=4 → ¬testCase «rav-zera» sides (area+added) limit := by
  unfold testCase at *
  grind

theorem openSideCalculation (sides : Nat) (area : Nat) (added : Nat) (limit : Nat) : sides<4 → (testCase «rav-zera» sides (area+added) limit ↔ limit-area≤added) := by
  unfold testCase at *
  grind

end Talmud.EnclosedGrain
