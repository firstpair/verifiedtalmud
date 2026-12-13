import VerifiedTalmud.Catalog

namespace Talmud.LoanDenial
open Catalog
set_option autoImplicit false

def debt (p : Person) (l r d : Prop) := l ∧ (¬r ∨ p=«rava» ∧ d)

theorem conflict (l r d : Prop) : (debt «rava» l r d ∧ ¬debt «abaye» l r d) ↔ l ∧ r ∧ d := by
  have diff : «rava» ≠ «abaye» := by decide
  unfold debt
  grind

theorem stable (l r : Prop) (x : debt «abaye» l r True) : debt «rava» l r False ∧ ¬r := by
  have diff : «rava» ≠ «abaye» := by decide
  unfold debt at x
  unfold debt
  grind

end Talmud.LoanDenial
