import VerifiedTalmud.Catalog

namespace Talmud.PassingWorshippers
open Catalog

/- SOURCE: Berakhot 27a:16.
MODELING: Interpret beyond four cubits strictly. Apply the reply only to passage in front and isolate this prohibition. -/

def bar (p : Person) (distance : Nat) (inFront : Prop) := p=«rabbi-yehoshua-b-levi» ∧ inFront ∧ distance≤4

theorem necessaryClearance (distance : Nat) (step : Nat) (inFront : Prop) : bar «rabbi-yehoshua-b-levi» distance inFront → (¬bar «rabbi-yehoshua-b-levi» (distance+step) inFront ↔ 4-distance<step) := by
  unfold bar at *
  grind

theorem directionMatters (distance : Nat) : ¬(bar «rabbi-yehoshua-b-levi» distance True ↔ bar «rabbi-yehoshua-b-levi» distance False) ↔ distance≤4 := by
  unfold bar at *
  grind

end Talmud.PassingWorshippers
