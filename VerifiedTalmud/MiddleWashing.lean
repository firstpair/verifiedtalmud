import VerifiedTalmud.Catalog

namespace Talmud.MiddleWashing
open Catalog
set_option autoImplicit false

def required (p : Person) (c d : Prop) := p=«rav-nachman-b-yaakov» ∧ (c ∨ d)

theorem combined (c d : Prop) : ¬required «rav-nachman-b-yaakov» c d ↔ ¬c ∧ ¬d := by
  unfold required at *
  grind

theorem replace (c d : Prop) (x : required «rav-nachman-b-yaakov» c d) : ¬required «rav-nachman-b-yaakov» c False ↔ ¬c ∧ d := by
  unfold required at *
  grind

end Talmud.MiddleWashing
