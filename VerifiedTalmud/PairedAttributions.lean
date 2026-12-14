import VerifiedTalmud.Catalog

namespace Talmud.PairedAttributions
open Catalog
set_option autoImplicit false

def proposal (p : Person) (a b : Prop) := p=«rava» ∧ a ∧ ¬b ∨ p=«rav-zera» ∧ ¬a ∧ b

theorem no_joint (a b : Prop) (x : proposal «rava» a b ∨ proposal «rav-zera» a b) (h : a) : ¬b ∧ ¬proposal «rav-zera» a b := by
  have distinct : «rava» ≠ «rav-zera» := by decide
  unfold proposal at *
  grind

theorem open_pair (a b : Prop) (x : proposal «rava» a b ∨ proposal «rav-zera» a b) : (proposal «rava» b a ∨ proposal «rav-zera» b a) ∧ ¬(a ↔ b) := by
  have distinct : «rava» ≠ «rav-zera» := by decide
  unfold proposal at *
  grind

end Talmud.PairedAttributions
