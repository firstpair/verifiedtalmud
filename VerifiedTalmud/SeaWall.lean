import VerifiedTalmud.Catalog

namespace Talmud.SeaWall
open Catalog
set_option autoImplicit false

def wall (h d w r : Prop) := ((r ↔ (w ∧ h) ∨ (¬w ∧ d)))

theorem tiberias (w r : Prop) (x : wall False True w r) : (r ↔ ¬w) ∧ ¬(r ↔ w) := by
  unfold wall at *
  grind

theorem certainty (h d : Prop) : ((wall h d True True ∧ wall h d False True) ∨ (wall h d True False ∧ wall h d False False)) ↔ (h ↔ d) := by
  unfold wall at *
  grind

end Talmud.SeaWall
