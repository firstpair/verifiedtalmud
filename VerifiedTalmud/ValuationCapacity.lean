import VerifiedTalmud.Catalog

namespace Talmud.ValuationCapacity
open Catalog
set_option autoImplicit false

def eligible (p : Person) (m v : Prop) := v ∨ (p=«rabbi-meir» ∧ ¬m) ∨ (p=«rabbi-yehudah-b-ilai» ∧ m)

theorem agreement (m v : Prop) : (eligible «rabbi-meir» m v ↔ eligible «rabbi-yehudah-b-ilai» m v) ↔ v := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold eligible at *
  grind

theorem exchange (m : Prop) : (eligible «rabbi-meir» m False ↔ eligible «rabbi-yehudah-b-ilai» (¬m) False) ∧ ¬(eligible «rabbi-meir» m False ∧ eligible «rabbi-yehudah-b-ilai» m False) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold eligible at *
  grind

end Talmud.ValuationCapacity
