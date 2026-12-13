import VerifiedTalmud.Catalog

namespace Talmud.LanternTests
open Catalog
set_option autoImplicit false

def lamp (v u : Prop) := (v ∧ u)

theorem single (v u : Prop) : ¬lamp v u ∧ (v ∨ u) ↔ (v ↔ ¬u) := by
  unfold lamp at *
  grind

theorem combined (v u : Prop) (k : ¬lamp v u) : (lamp True u ↔ ¬lamp v True) ↔ (v ∨ u) := by
  unfold lamp at *
  grind

end Talmud.LanternTests
