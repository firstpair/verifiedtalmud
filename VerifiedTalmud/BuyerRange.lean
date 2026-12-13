import VerifiedTalmud.Catalog

namespace Talmud.BuyerRange
open Catalog
set_option autoImplicit false

def analogy (p : Person) (a b x : Prop) := p=«rav-hillel» ∧ ((a → b) ∧ (b → x))

theorem objection (a b x : Prop) (h : analogy «rav-hillel» a b x) (n : ¬x) : ¬a ∧ ¬b := by
  unfold analogy at *
  grind

theorem test (a x : Prop) : (analogy «rav-hillel» a True x ∨ analogy «rav-hillel» a False x) ↔ (a → x) := by
  unfold analogy at *
  grind

end Talmud.BuyerRange
