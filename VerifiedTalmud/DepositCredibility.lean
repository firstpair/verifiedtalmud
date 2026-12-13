import VerifiedTalmud.Catalog

namespace Talmud.DepositCredibility
open Catalog
set_option autoImplicit false

def credits (p : Person) (h t d : Prop) := (p=«rav-huna» ∧ (d ↔ h)) ∨ (p=«rav-chisda» ∧ (d ↔ t))

theorem split (h t d : Prop) (x : credits «rav-huna» h t d) : ¬credits «rav-chisda» h t d ↔ ¬(h ↔ t) := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold credits at *
  grind

theorem caseResult (p : Person) (d : Prop) (x : credits p False True d) : (d ↔ p=«rav-chisda») ∧ (¬d ↔ p=«rav-huna») := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold credits at *
  grind

end Talmud.DepositCredibility
