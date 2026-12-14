import VerifiedTalmud.Catalog

namespace Talmud.WaterRepairDirection
open Catalog
set_option autoImplicit false

def assists (p : Person) (i j : Nat) (r : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((r ∧ j≤i) ∨ (¬r ∧ i≤j))

theorem duality (i j : Nat) : (assists «rav-yehudah-b-yechezkel» i j True ↔ assists «rav-yehudah-b-yechezkel» j i False) ∧ ((assists «rav-yehudah-b-yechezkel» i j True ∧ assists «rav-yehudah-b-yechezkel» i j False) ↔ i=j) := by
  unfold assists at *
  grind

theorem transitive (i j k : Nat) (r : Prop) (x : assists «rav-yehudah-b-yechezkel» i j r) (y : assists «rav-yehudah-b-yechezkel» j k r) : assists «rav-yehudah-b-yechezkel» i k r ∧ (i=k → i=j) := by
  unfold assists at *
  grind

end Talmud.WaterRepairDirection
