import VerifiedTalmud.Catalog

namespace Talmud.AnnualObjection
open Catalog
set_option autoImplicit false

def annual (p : Person) (c r b : Prop) := p=«rava» ∧ c ∧ (c ∧ b → r) ∨ p=«abaye» ∧ ¬r

theorem missing_bridge (c r b : Prop) (x : annual «rava» c r b) (y : annual «abaye» c r b) : c ∧ ¬b := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold annual at *
  grind

theorem compatibility (c b : Prop) : (∃ r, annual «rava» c r b ∧ annual «abaye» c r b) ↔ c ∧ ¬b := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold annual at *
  constructor
  · grind
  · intro h
    exact ⟨False, by grind⟩

end Talmud.AnnualObjection
