import VerifiedTalmud.Catalog

namespace Talmud.VineyardDistanceMaxim
open Catalog
set_option autoImplicit false

def bar (d e : Prop) := (d ∨ e)

theorem added (d e : Prop) : (bar d e ∧ ¬d ↔ e ∧ ¬d) ∧ (d → bar d e) := by
  unfold bar at *
  grind

theorem scope (d e : Prop) (x : ¬bar d e) : ¬e ∧ ¬d ∧ ¬bar e d := by
  unfold bar at *
  grind

end Talmud.VineyardDistanceMaxim
