import VerifiedTalmud.Catalog

namespace Talmud.PentecostOmission
open Catalog
set_option autoImplicit false

def festival (a t w : Prop) := ((a → t) ∧ (w ↔ ¬t))

theorem mark (a t w : Prop) (x : festival a t w) : (w → ¬a) ∧ ¬(a ∧ w) := by
  unfold festival at *
  grind

theorem limit (w : Prop) : (festival True True w ∧ festival False True w) ↔ ¬w := by
  unfold festival at *
  grind

end Talmud.PentecostOmission
