import VerifiedTalmud.Catalog

namespace Talmud.RidingModes
open Catalog
set_option autoImplicit false

def inference (p : Person) (r l d : Prop) := p=«rabbi-meir» ∧ ((r ∨ l) ∧ (d → r))

theorem leading (r d : Prop) (h : inference «rabbi-meir» r False d) : r ∧ inference «rabbi-meir» r True d := by
  unfold inference at *
  grind

theorem limit (d : Prop) : inference «rabbi-meir» False True d ↔ ¬d := by
  unfold inference at *
  grind

end Talmud.RidingModes
