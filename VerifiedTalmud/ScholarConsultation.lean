import VerifiedTalmud.Catalog

namespace Talmud.ScholarConsultation
open Catalog
set_option autoImplicit false

def consult (p : Person) (s q : Prop) := p=«abaye» ∧ q ∨ p=«rava» ∧ (q ↔ ¬s)

theorem separate (s : Prop) : consult «abaye» s True ∧ ¬consult «rava» s True ↔ s := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold consult at *
  grind

theorem common (s q : Prop) : consult «abaye» s q ∧ consult «rava» s q ↔ ¬s ∧ q := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold consult at *
  grind

end Talmud.ScholarConsultation
