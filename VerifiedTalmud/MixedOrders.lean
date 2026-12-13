import VerifiedTalmud.Catalog

namespace Talmud.MixedOrders
open Catalog
set_option autoImplicit false

def displaced (a b : Prop) := (¬a ∧ b)

theorem order (a b : Prop) : (displaced a b ∨ displaced b a) ↔ ¬(a ↔ b) := by
  unfold displaced at *
  grind

theorem preserved (a b : Prop) : (¬displaced a b ∧ ¬displaced b a) ↔ (a ↔ b) := by
  unfold displaced at *
  grind

end Talmud.MixedOrders
