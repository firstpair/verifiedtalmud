import VerifiedTalmud.Catalog

namespace Talmud.ImpedimentSource
open Catalog
set_option autoImplicit false

def wifeStatus (m g w : Prop) := ((m ↔ g) ∧ (m ↔ w))

theorem align (m g w : Prop) (x : wifeStatus m g w) : (g ↔ w) ∧ ¬(g ↔ ¬w) := by
  unfold wifeStatus at *
  grind

theorem swap (m g w : Prop) (x : wifeStatus m g w) : wifeStatus (¬m) (¬g) (¬w) ∧ ¬wifeStatus m (¬g) w := by
  unfold wifeStatus at *
  grind

end Talmud.ImpedimentSource
