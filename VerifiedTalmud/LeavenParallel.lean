import VerifiedTalmud.Catalog

namespace Talmud.LeavenParallel
open Catalog
set_option autoImplicit false

def ban (p : Person) (o v : Prop) := p=«rav-aha-b-yaakov» ∧ o ∨ p=«rava» ∧ v

theorem gap (o v : Prop) : ¬(ban «rav-aha-b-yaakov» o v ↔ ban «rava» o v) ↔ ¬(o ↔ v) := by
  have distinct : «rav-aha-b-yaakov» ≠ «rava» := by decide
  unfold ban at *
  grind

theorem overlap (o v : Prop) : ban «rav-aha-b-yaakov» o v ∧ ban «rava» o v ↔ o ∧ v := by
  have distinct : «rav-aha-b-yaakov» ≠ «rava» := by decide
  unfold ban at *
  grind

end Talmud.LeavenParallel
