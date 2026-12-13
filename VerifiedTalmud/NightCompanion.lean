import VerifiedTalmud.Catalog

namespace Talmud.NightCompanion
open Catalog
set_option autoImplicit false

def instructions (c w j : Prop) := ((c → w) ∧ (¬c → j))

theorem split (c w j : Prop) (h : instructions c w j) : (w ∨ j) ∧ (¬w → ¬c) := by
  unfold instructions at *
  grind

theorem independent (w j : Prop) : (instructions True w j ∧ instructions False w j) ↔ w ∧ j := by
  unfold instructions at *
  grind

end Talmud.NightCompanion
