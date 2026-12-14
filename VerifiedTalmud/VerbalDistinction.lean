import VerifiedTalmud.Catalog

namespace Talmud.VerbalDistinction
open Catalog
set_option autoImplicit false

def proposal (p : Person) (a b v : Prop) := p=«rav-nachman-b-yaakov» ∧ ((a ↔ ¬b) ∧ (a → v) ∧ (b → v))

theorem necessity (a b v : Prop) (x : proposal «rav-nachman-b-yaakov» a b v) : v ∧ ¬(a ∧ b) := by
  unfold proposal at *
  grind

theorem replacement (a b : Prop) (y : ¬a) (z : ¬b) : ¬proposal «rav-nachman-b-yaakov» a b True := by
  unfold proposal at *
  grind

end Talmud.VerbalDistinction
