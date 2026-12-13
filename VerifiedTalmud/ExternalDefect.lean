import VerifiedTalmud.Catalog

namespace Talmud.ExternalDefect
open Catalog
set_option autoImplicit false

def external (p : Person) (i e : Prop) := p=«rav-huna» ∧ i ∧ e

theorem limit (i e : Prop) (a : i) : ¬external «rav-huna» i e ↔ ¬e := by
  unfold external at *
  grind

theorem loss (i e : Prop) (a : external «rav-huna» i e) : e ∧ ¬external «rav-huna» False e ∧ ¬external «rav-huna» i False := by
  unfold external at *
  grind

end Talmud.ExternalDefect
