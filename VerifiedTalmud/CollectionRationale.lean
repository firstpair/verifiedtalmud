import VerifiedTalmud.Catalog

namespace Talmud.CollectionRationale
open Catalog
set_option autoImplicit false

def answer (p : Person) (x c : Prop) := p=«abaye» ∧ x ∨ p=«rava» ∧ c

theorem division (x c : Prop) : (answer «abaye» x c ∧ ¬ answer «rava» x c) ↔ x ∧ ¬c := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold answer at *
  grind

theorem underdetermined (x c : Prop) (h : answer «abaye» x c ∨ answer «rava» x c) : ((answer «abaye» x c ↔ answer «rava» x c) ↔ x ∧ c) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold answer at *
  grind

end Talmud.CollectionRationale
