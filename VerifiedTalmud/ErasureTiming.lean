import VerifiedTalmud.Catalog

namespace Talmud.ErasureTiming
open Catalog
set_option autoImplicit false

def pair (p : Person) (a b c : Prop) := p=«rav» ∧ (a ↔ ¬b) ∨ p=«rava» ∧ a ∧ b ∧ c

theorem exclusive (a b c : Prop) (h : pair «rava» a b c) : ¬pair «rav» a b c ∧ c := by
  have distinct : «rav» ≠ «rava» := by decide
  unfold pair at *
  grind

theorem content (a b : Prop) : pair «rava» a b True ∧ ¬pair «rava» a b False ↔ a ∧ b := by
  have distinct : «rav» ≠ «rava» := by decide
  unfold pair at *
  grind

end Talmud.ErasureTiming
