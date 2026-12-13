import VerifiedTalmud.Catalog

namespace Talmud.GuardFromBeginning
open Catalog

/- SOURCE: Pesachim 40a:18.
MODELING: Use Rava's direction to turn the sheaves with intent as evidence of coverage from the first modeled operation through completion. Assume uninterrupted guarding once begun. -/

def covers (p : Person) (start : Nat) (turn : Nat) (knead : Nat) (finish : Nat) := p=rava ∧ start≤turn ∧ turn≤knead ∧ knead≤finish

theorem lateStartGap (turn : Nat) (knead : Nat) (finish : Nat) : turn<knead → knead≤finish → ¬covers rava knead turn knead finish ∧ knead≤finish := by
  unfold covers at *
  grind

theorem durationLowerBound (start : Nat) (turn : Nat) (knead : Nat) (finish : Nat) : covers rava start turn knead finish → turn-start+(knead-turn)+(finish-knead)=finish-start ∧ (finish-start=(knead-turn)+(finish-knead) ↔ start=turn) := by
  unfold covers at *
  grind

end Talmud.GuardFromBeginning
