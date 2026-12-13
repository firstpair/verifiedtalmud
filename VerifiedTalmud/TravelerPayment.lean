import VerifiedTalmud.Catalog

namespace Talmud.TravelerPayment
open Catalog
set_option autoImplicit false

def reading (p : Person) (x e : Prop) := p=«rav-chisda» ∧ x ∧ ¬e

theorem limit (x e : Prop) (a : reading «rav-chisda» x e) : ¬(x → e) ∧ ¬(¬e → ¬x) := by
  unfold reading at *
  grind

theorem objection (x e : Prop) (a : x → e) : ¬reading «rav-chisda» x e := by
  unfold reading at *
  grind

end Talmud.TravelerPayment
