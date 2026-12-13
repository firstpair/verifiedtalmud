import VerifiedTalmud.Catalog

namespace Talmud.CelestialMonth
open Catalog
set_option autoImplicit false

def sanctification (v h e : Prop) := ((¬v → h) ∧ (h → ¬e))

theorem necessity (v h e : Prop) (x : sanctification v h e) (a : e) : v ∧ ¬h := by
  unfold sanctification at *
  grind

theorem openCase (v : Prop) : (sanctification v False True ∧ sanctification v False False) ↔ v := by
  unfold sanctification at *
  grind

end Talmud.CelestialMonth
