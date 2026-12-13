import VerifiedTalmud.Catalog

namespace Talmud.IncidentalBenefit
open Catalog
set_option autoImplicit false

def permit (p : Person) (a i : Prop) := ¬i ∧ (p=«abaye» ∨ p=«rava» ∧ ¬a)

theorem separate (a i : Prop) : permit «abaye» a i ∧ ¬permit «rava» a i ↔ a ∧ ¬i := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold permit at *
  grind

theorem common (a i : Prop) : permit «abaye» a i ∧ permit «rava» a i ↔ ¬i ∧ ¬a := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold permit at *
  grind

end Talmud.IncidentalBenefit
