import VerifiedTalmud.Catalog

namespace Talmud.BreadPlans
open Catalog
set_option autoImplicit false

def bread (p : Person) (b a : Prop) := p=«rav-zera» ∧ (b → ¬a)

theorem olive (b a : Prop) (h : bread «rav-zera» b a) (x : a) : ¬b ∧ bread «rav-zera» b False := by
  unfold bread at *
  grind

theorem grapes (a : Prop) : (bread «rav-zera» True a ∧ bread «rav-zera» False a) ↔ ¬a := by
  unfold bread at *
  grind

end Talmud.BreadPlans
