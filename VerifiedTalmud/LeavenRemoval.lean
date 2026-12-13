import VerifiedTalmud.Catalog

namespace Talmud.LeavenRemoval
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:4:7.
MODELING: For leavened matter compare Yose bar Hanina’s restricted application of the larger date threshold with Yohanan’s common olive amount. These are quantities in a common unit. -/

def splitTest (p : Person) (amount : Nat) (olive : Nat) (dateSize : Nat) (eating : Prop) := p=«rabbi-yose-b-chanina» ∧ ((eating ∧ olive≤amount) ∨ (¬eating ∧ dateSize≤amount))

def uniform (p : Person) (amount : Nat) (olive : Nat) := p=«rabbi-yochanan-b-napacha» ∧ olive≤amount

theorem removalInterval (amount : Nat) (olive : Nat) (dateSize : Nat) (eating : Prop) : uniform «rabbi-yochanan-b-napacha» amount olive ∧ ¬splitTest «rabbi-yose-b-chanina» amount olive dateSize eating ↔ ¬eating ∧ olive≤amount ∧ amount<dateSize := by
  unfold splitTest uniform at *
  grind

theorem orderedThresholds (amount : Nat) (olive : Nat) (dateSize : Nat) (eating : Prop) : olive≤dateSize → splitTest «rabbi-yose-b-chanina» amount olive dateSize eating → uniform «rabbi-yochanan-b-napacha» amount olive := by
  unfold splitTest uniform at *
  grind

end Talmud.LeavenRemoval
