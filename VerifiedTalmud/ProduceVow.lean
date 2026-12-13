import VerifiedTalmud.Catalog

namespace Talmud.ProduceVow
open Catalog
set_option autoImplicit false

def restricted (p : Person) (d f : Prop) := p=«rav-huna» ∧ ¬d ∧ f

theorem two (d f g : Prop) : restricted «rav-huna» d f ∧ restricted «rav-huna» d g ↔ ¬d ∧ f ∧ g := by
  unfold restricted at *
  grind

theorem infer (d f : Prop) (h : f) : ¬restricted «rav-huna» d f ↔ d := by
  unfold restricted at *
  grind

end Talmud.ProduceVow
