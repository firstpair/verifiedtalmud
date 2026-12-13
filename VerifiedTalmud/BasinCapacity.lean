import VerifiedTalmud.Catalog

namespace Talmud.BasinCapacity
open Catalog

/- SOURCE: Zevachim 19b:11.
MODELING: Rabbi Yose son of Rabbi Hanina's four-person minimum in a common unit with equal positive portions. Consider capacity alone. -/

def minimum (p : Person) (contents : Nat) (portion : Nat) := p=«rabbi-yose-b-chanina» ∧ 0<portion ∧ 4*portion≤contents

theorem correctingAShortage (contents : Nat) (portion : Nat) (added : Nat) : 0<portion → contents<4*portion → (minimum «rabbi-yose-b-chanina» (contents+added) portion ↔ 4*portion-contents≤added) := by
  unfold minimum at *
  grind

theorem exactlyThreePortions (contents : Nat) (portion : Nat) (added : Nat) : 0<portion → contents=3*portion → (minimum «rabbi-yose-b-chanina» (contents+added) portion ↔ portion≤added) := by
  unfold minimum at *
  grind

end Talmud.BasinCapacity
