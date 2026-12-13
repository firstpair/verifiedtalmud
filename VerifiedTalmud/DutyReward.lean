import VerifiedTalmud.Catalog

namespace Talmud.DutyReward
open Catalog

/- SOURCE: Kiddushin 31a:11.
MODELING: Hanina’s ordering applied to the same deed on an illustrative discrete reward scale. -/

def ranked (p : Person) (voluntary : Nat) (commanded : Nat) := p=«rabbi-chanina-b-chama» ∧ voluntary<commanded

theorem transferFloor (voluntary : Nat) (commanded : Nat) (floorReward : Nat) : ranked «rabbi-chanina-b-chama» voluntary commanded → floorReward≤voluntary → floorReward+1≤commanded := by
  unfold ranked at *
  grind

theorem transferCeiling (voluntary : Nat) (commanded : Nat) (floorReward : Nat) : ranked «rabbi-chanina-b-chama» voluntary commanded → commanded≤floorReward → voluntary+1≤floorReward := by
  unfold ranked at *
  grind

end Talmud.DutyReward
