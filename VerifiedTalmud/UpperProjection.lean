import VerifiedTalmud.Catalog

namespace Talmud.UpperProjection
open Catalog
set_option autoImplicit false

def reason (p : Person) (a b : Prop) := p=«rav-nachman-b-yaakov» ∧ (¬a → b)

theorem undecided (a b : Prop) : reason «rav-nachman-b-yaakov» a b ∧ reason «rav-nachman-b-yaakov» (¬a) b ↔ b := by
  unfold reason at *
  grind

theorem limit (a b : Prop) (x : reason «rav-nachman-b-yaakov» a b) (y : ¬b) : a ∧ ¬reason «rav-nachman-b-yaakov» (¬a) b := by
  unfold reason at *
  grind

end Talmud.UpperProjection
