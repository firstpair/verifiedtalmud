import VerifiedTalmud.Catalog

namespace Talmud.ProphetDispute
open Catalog
set_option autoImplicit false

def scopeOf (p : Person) (i t : Prop) := p=«abaye» ∧ i ∨ p=«rava» ∧ (i ∨ t)

theorem difference (i t : Prop) : (scopeOf «rava» i t ∧ ¬scopeOf «abaye» i t) ↔ ¬i ∧ t := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold scopeOf at *
  grind

theorem shared (i t : Prop) : (scopeOf «rava» i t ↔ scopeOf «abaye» i t) ↔ i ∨ ¬t := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold scopeOf at *
  grind

end Talmud.ProphetDispute
