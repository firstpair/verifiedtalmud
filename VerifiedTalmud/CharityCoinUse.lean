import VerifiedTalmud.Catalog

namespace Talmud.CharityCoinUse
open Catalog
set_option autoImplicit false

def coin (p : Person) (l r : Prop) := p=«rav-zera» ∧ l ∧ r ∨ p=«rava» ∧ r

theorem separate (l r : Prop) : (coin «rava» l r ∧ ¬coin «rav-zera» l r) ↔ ¬l ∧ r := by
  have distinct : «rav-zera» ≠ «rava» := by decide
  unfold coin at *
  grind

theorem infer (l r : Prop) (h : coin «rava» l r) : (coin «rav-zera» l r ↔ ¬coin «rav-zera» (¬l) r) := by
  have distinct : «rav-zera» ≠ «rava» := by decide
  unfold coin at *
  grind

end Talmud.CharityCoinUse
