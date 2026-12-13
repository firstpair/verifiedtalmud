import VerifiedTalmud.Catalog

namespace Talmud.DomainBeam
open Catalog
set_option autoImplicit false

def joinHalves (p : Person) (l b : Prop) := p=«abaye» ∧ l ∨ p=«rava» ∧ l ∧ ¬b

theorem separation (l b : Prop) : (joinHalves «abaye» l b ∧ ¬ joinHalves «rava» l b) ↔ l ∧ b := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold joinHalves at *
  grind

theorem reverse (l b : Prop) : (joinHalves «rava» l b → joinHalves «abaye» l b) ∧ ((joinHalves «rava» l b ↔ joinHalves «abaye» l b) ↔ ¬l ∨ ¬b) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold joinHalves at *
  grind

end Talmud.DomainBeam
