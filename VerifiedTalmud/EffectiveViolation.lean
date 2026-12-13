import VerifiedTalmud.Catalog

namespace Talmud.EffectiveViolation
open Catalog
set_option autoImplicit false

def account (p : Person) (s e : Prop) := p=«abaye» ∧ s ∧ e ∨ p=«rava» ∧ s ∧ ¬e

theorem silence (s e : Prop) : (account «abaye» s e ∨ account «rava» s e) ↔ s := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold account at *
  grind

theorem reverse (s e : Prop) : account «abaye» s e ↔ account «rava» s (¬e) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold account at *
  grind

end Talmud.EffectiveViolation
