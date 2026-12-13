import VerifiedTalmud.Catalog

namespace Talmud.UnintendedCertainty
open Catalog
set_option autoImplicit false

def incidental (p : Person) (d i v : Prop) := p=«rava» ∧ ((v ↔ d ∨ i))

theorem inevitable (d i v : Prop) (h : incidental «rava» d i v) : (¬d ∧ v ↔ ¬d ∧ i) ∧ (¬v → ¬i) := by
  unfold incidental at *
  grind

theorem reconciliation (d i v : Prop) (h : incidental «rava» d i v) : ((v ↔ d) ↔ (i → d)) := by
  unfold incidental at *
  grind

end Talmud.UnintendedCertainty
