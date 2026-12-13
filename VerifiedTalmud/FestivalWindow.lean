import VerifiedTalmud.Catalog

namespace Talmud.FestivalWindow
open Catalog
set_option autoImplicit false

def available (f y : Prop) := (¬f ∧ ¬y)

theorem sukkot (f y : Prop) (x : ¬f) : (available f y ↔ ¬y) := by
  unfold available at *
  grind

theorem independent (f y : Prop) : (¬ available f y ∧ (available False y ∨ available f False)) ↔ ¬(f ↔ y) := by
  unfold available at *
  grind

end Talmud.FestivalWindow
