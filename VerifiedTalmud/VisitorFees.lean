import VerifiedTalmud.Catalog

namespace Talmud.VisitorFees
open Catalog
set_option autoImplicit false

def benefit (p : Person) (s f : Prop) := p=«shmuel-(amora)» ∧ s ∧ f

theorem fee (s f : Prop) : benefit «shmuel-(amora)» s f ∧ ¬benefit «shmuel-(amora)» (¬s) f ↔ s ∧ f := by
  unfold benefit at *
  grind

theorem change (s f : Prop) (a : benefit «shmuel-(amora)» s f) : ¬benefit «shmuel-(amora)» False f ∧ ¬benefit «shmuel-(amora)» s False ∧ f := by
  unfold benefit at *
  grind

end Talmud.VisitorFees
