import VerifiedTalmud.Catalog

namespace Talmud.PassingImpurity
open Catalog
set_option autoImplicit false

def bars (p : Person) (s f : Prop) := s ∧ (f ∨ p=«rava»)

theorem stationary (s f : Prop) : ¬(bars «rava» s f ↔ bars «abaye» s f) ↔ s ∧ ¬f := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold bars at *
  grind

theorem change (s : Prop) (h : bars «rava» s False) : ¬bars «abaye» s False ∧ bars «abaye» s True ∧ bars «rava» s True := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold bars at *
  grind

end Talmud.PassingImpurity
