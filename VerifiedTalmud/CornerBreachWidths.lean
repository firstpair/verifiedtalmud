import VerifiedTalmud.Catalog

namespace Talmud.CornerBreachWidths
open Catalog

/- SOURCE: Eruvin 6a:1–4.
MODELING: Compare an ordinary side opening with a corner breach. Use six handbreadths to the cubit and upper bounds inclusive as in the supplied explanation. Other prerequisites are held fixed. -/

def withinLimit (p : Person) (corner : Prop) (width : Nat) :=
 (p=«rav-huna-b-r-yehoshua» ∧ (width≤4 ∨ (¬corner ∧ width≤60))) ∨ (p=«rav-huna» ∧ (width≤4))

theorem contrast (corner : Prop) (width : Nat) : withinLimit «rav-huna-b-r-yehoshua» corner width ∧ ¬withinLimit «rav-huna» corner width ↔ ¬corner ∧ 4<width ∧ width≤60 := by
  have ne : «rav-huna-b-r-yehoshua» ≠ «rav-huna» := by decide
  unfold withinLimit; grind

theorem intersection (corner : Prop) (width : Nat) : corner → (withinLimit «rav-huna-b-r-yehoshua» corner width ∧ withinLimit «rav-huna» corner width ↔ width≤4) := by
  have ne : «rav-huna-b-r-yehoshua» ≠ «rav-huna» := by decide
  unfold withinLimit; grind

end Talmud.CornerBreachWidths
