import VerifiedTalmud.Catalog

namespace Talmud.SharedRamp
open Catalog
set_option autoImplicit false

def answer (p : Person) (a x : Prop) := p=«abaye» ∧ ¬x ∨ p=«rava» ∧ ¬a

theorem contrast (a x : Prop) : answer «rava» a x ∧ ¬answer «abaye» a x ↔ x ∧ ¬a := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold answer at *
  grind

theorem coincide (a x : Prop) : (answer «rava» a x ↔ answer «abaye» a x) ↔ (a ↔ x) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold answer at *
  grind

end Talmud.SharedRamp
