import VerifiedTalmud.Catalog

namespace Talmud.FetalTransfer
open Catalog
set_option autoImplicit false

def acquires (p : Person) (d : Prop) := p=«rav-nachman-b-yaakov» ∧ d ∨ p=«rav-sheshet»

theorem delay (d : Prop) : (acquires «rav-nachman-b-yaakov» d ↔ acquires «rav-sheshet» d) ↔ d := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-sheshet» := by decide
  unfold acquires at *
  grind

theorem third (d : Prop) : (acquires «rav-nachman-b-yaakov» d ↔ acquires «rav-huna» d) ↔ ¬d := by
  have a : «rav-nachman-b-yaakov» ≠ «rav-sheshet» := by decide
  have b : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  have c : «rav-huna» ≠ «rav-sheshet» := by decide
  unfold acquires
  grind

end Talmud.FetalTransfer
