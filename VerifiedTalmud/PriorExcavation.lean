import VerifiedTalmud.Catalog

namespace Talmud.PriorExcavation
open Catalog
set_option autoImplicit false

def barrier (p : Person) (c d : Prop) := p=«abaye» ∧ c ∨ p=«rava» ∧ d

theorem contrast (c d : Prop) : (barrier «rava» c d ∧ ¬barrier «abaye» c d) ↔ ¬c ∧ d := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold barrier at *
  grind

theorem agreement (c d : Prop) : (barrier «rava» c d ↔ barrier «abaye» c d) ↔ (c ↔ d) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold barrier at *
  grind

end Talmud.PriorExcavation
