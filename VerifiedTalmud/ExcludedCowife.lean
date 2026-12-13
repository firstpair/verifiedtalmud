import VerifiedTalmud.Catalog

namespace Talmud.ExcludedCowife
open Catalog
set_option autoImplicit false

def comparison (p : Person) (d e i : Prop) := p=«rav-zera» ∧ ((i ↔ d ∧ ¬e))

theorem override (d i : Prop) (x : comparison «rav-zera» d False i) : (¬comparison «rav-zera» d True i ↔ d) := by
  unfold comparison at *
  grind

theorem elimination (d i : Prop) : comparison «rav-zera» d True i ↔ comparison «rav-zera» False False i := by
  unfold comparison at *
  grind

end Talmud.ExcludedCowife
