import VerifiedTalmud.Catalog

namespace Talmud.MutualRooting
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 1:1:2–3.
MODELING: The two linked roots depend on both lands. Model Johanan’s ownership objection alone, holding other disqualifications aside. -/

def clearTitle (p : Person) (oldOwned : Prop) (newOwned : Prop) := p=«rabbi-yochanan-b-napacha» ∧ oldOwned ∧ newOwned

def localOnly (oldOwned : Prop) (newOwned : Prop) (oldFruit : Prop) := (oldFruit ∧ oldOwned) ∨ (¬oldFruit ∧ newOwned)

theorem mistakenLocalTest (oldOwned : Prop) (newOwned : Prop) (oldFruit : Prop) : localOnly oldOwned newOwned oldFruit → (¬clearTitle «rabbi-yochanan-b-napacha» oldOwned newOwned ↔ (oldFruit ∧ ¬newOwned) ∨ (¬oldFruit ∧ ¬oldOwned)) := by
  unfold clearTitle localOnly at *
  grind

theorem bothDirections (oldOwned : Prop) (newOwned : Prop) : clearTitle «rabbi-yochanan-b-napacha» oldOwned newOwned ↔ localOnly oldOwned newOwned True ∧ localOnly oldOwned newOwned False := by
  unfold clearTitle localOnly at *
  grind

end Talmud.MutualRooting
