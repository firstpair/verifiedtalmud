import VerifiedTalmud.Catalog

namespace Talmud.AmuletLeather
open Catalog
set_option autoImplicit false

def utensil (u t f : Prop) := ((f ↔ ¬u ∧ ¬t))

theorem difference (u t : Prop) : (utensil u t True ∧ ¬utensil True t True) ↔ ¬u ∧ ¬t := by
  unfold utensil at *
  grind

theorem alternatives (u t : Prop) : (utensil u t False ∧ utensil (¬u) t False) ↔ t := by
  unfold utensil at *
  grind

end Talmud.AmuletLeather
