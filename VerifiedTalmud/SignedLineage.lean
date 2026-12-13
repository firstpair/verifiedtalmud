import VerifiedTalmud.Catalog

namespace Talmud.SignedLineage
open Catalog
set_option autoImplicit false

def allocation (p q : Person) (a b : Prop) := p=«rav-huna» ∧ q=«rav-chisda» ∧ (a ∨ b) ∧ ¬(a ∧ b)

theorem deduce (a b : Prop) (x : allocation «rav-huna» «rav-chisda» a b) : (a ↔ ¬b) ∧ (b ↔ ¬a) := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold allocation at *
  grind

theorem symmetry (a b : Prop) (h : allocation «rav-huna» «rav-chisda» a b) : allocation «rav-huna» «rav-chisda» b a ∧ ¬(a ↔ b) := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold allocation at *
  grind

end Talmud.SignedLineage
