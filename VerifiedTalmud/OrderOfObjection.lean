import VerifiedTalmud.Catalog

namespace Talmud.OrderOfObjection
open Catalog

/- SOURCE: Eruvin 67b:18–19.
MODELING: Apply the quoted sequence attributed to Rav Yehuda in a two-category case. Torah false denotes a rabbinic question. Compare strict times, not the merits of the objection. -/

def sequence (p : Person) (action : Nat) (objection : Nat) (torah : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((torah ∧ objection<action) ∨ (¬torah ∧ action<objection))

theorem classificationFromSequence (action : Nat) (objection : Nat) (torah : Prop) : sequence «rav-yehudah-b-yechezkel» action objection torah → (action<objection ↔ ¬torah) ∧ action≠objection := by
  unfold sequence at *
  grind

theorem delayLimit (action : Nat) (objection : Nat) (torah : Prop) : sequence «rav-yehudah-b-yechezkel» action objection torah → torah → ∀ n : Nat, sequence «rav-yehudah-b-yechezkel» action (objection+n) torah ↔ n<action-objection := by
  unfold sequence at *
  grind

end Talmud.OrderOfObjection
