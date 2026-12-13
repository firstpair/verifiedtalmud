import VerifiedTalmud.Catalog

namespace Talmud.DepositReturn
open Catalog
set_option autoImplicit false

def escape (p : Person) (d w r : Prop) := p=«rava» ∧ ((¬w ∧ ¬d) ∨ (r ∧ ¬d))

theorem witness (d w : Prop) : (escape «rava» d w True ∧ ¬escape «rava» d w False) ↔ w ∧ ¬d := by
  unfold escape at *
  grind

theorem document (d : Prop) : (¬escape «rava» d False True ∧ ¬escape «rava» d True True) ↔ d := by
  unfold escape at *
  grind

end Talmud.DepositReturn
