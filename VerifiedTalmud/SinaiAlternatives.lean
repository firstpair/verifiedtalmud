import VerifiedTalmud.Catalog

namespace Talmud.SinaiAlternatives
open Catalog
set_option autoImplicit false

def deduce (p : Person) (m s g : Prop) := p=«rav-chisda» ∧ ((¬m ∧ ¬s) ∧ (m ∨ s ∨ g))

theorem closed (m s g : Prop) (x : deduce «rav-chisda» m s g) : g ∧ ¬(m ∨ s) := by
  unfold deduce at *
  grind

theorem gap (m s : Prop) (h : ¬m ∧ ¬s) : deduce «rav-chisda» m s True ∧ ¬deduce «rav-chisda» m s False := by
  unfold deduce at *
  grind

end Talmud.SinaiAlternatives
