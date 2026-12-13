import VerifiedTalmud.Catalog

namespace Talmud.PillowAlignment
open Catalog
set_option autoImplicit false

def counter (p : Person) (d h b : Prop) := p=«rava» ∧ (d ∧ b ∧ ¬h)

theorem scope (d h b : Prop) (x : counter «rava» d h b) : ¬(d → ¬b) ∧ (d → ¬h) := by
  unfold counter at *
  grind

theorem test (d b : Prop) : (counter «rava» d False b ∧ ¬ counter «rava» d True b) ↔ d ∧ b := by
  unfold counter at *
  grind

end Talmud.PillowAlignment
