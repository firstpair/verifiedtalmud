import VerifiedTalmud.Catalog

namespace Talmud.SecondaryWhites
open Catalog
set_option autoImplicit false

def extensionRule (p : Person) (s w b : Prop) := p=«rav-zera» ∧ ((s ∧ w → b))

theorem test (s w b : Prop) (x : extensionRule «rav-zera» s w b) (v : s) (n : ¬b) : ¬w ∧ ¬extensionRule «rav-zera» s True b := by
  unfold extensionRule at *
  grind

theorem routes (s w b : Prop) (x : extensionRule «rav-zera» s w b) (t : Prop) (y : extensionRule «rav-zera» s t b) (a : s) (f : ¬b) : ¬(w ∨ t) := by
  unfold extensionRule at *
  grind

end Talmud.SecondaryWhites
