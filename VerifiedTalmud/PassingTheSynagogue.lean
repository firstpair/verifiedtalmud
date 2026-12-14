import VerifiedTalmud.Catalog

namespace Talmud.PassingTheSynagogue
open Catalog
set_option autoImplicit false

def concern (p : Person) (e s b r t : Prop) := p=«abaye» ∧ (¬e ∧ ¬s ∧ ¬b ∧ ¬r ∧ ¬t)

theorem defeat (e s b r t : Prop) : ¬concern «abaye» e s b r t ↔ e ∨ s ∨ b ∨ r ∨ t := by
  unfold concern at *
  grind

theorem residual (e s b r t : Prop) (x : ¬concern «abaye» e s b r t) (k : ¬e ∧ ¬s ∧ ¬t) : b ∨ r := by
  unfold concern at *
  grind

end Talmud.PassingTheSynagogue
