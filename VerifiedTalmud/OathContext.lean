import VerifiedTalmud.Catalog

namespace Talmud.OathContext
open Catalog
set_option autoImplicit false

def pay (p : Person) (o : Prop) := p=«rav-huna» ∨ (p=«rav-nachman-b-yaakov» ∧ o)

theorem difference (o : Prop) : pay «rav-huna» o ∧ ¬pay «rav-nachman-b-yaakov» o ↔ ¬o := by
  have distinct : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold pay at *
  grind

theorem infer (o : Prop) (a : pay «rav-nachman-b-yaakov» o) : o ∧ pay «rav-huna» o ∧ ¬pay «rav-nachman-b-yaakov» False := by
  have distinct : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold pay at *
  grind

end Talmud.OathContext
