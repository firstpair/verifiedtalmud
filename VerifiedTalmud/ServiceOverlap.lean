import VerifiedTalmud.Catalog

namespace Talmud.ServiceOverlap
open Catalog
set_option autoImplicit false

def tasks (p : Person) (f s m : Prop) := p=«rav-huna» ∧ ((s ∨ ¬f) ∧ ¬(m ∧ s))

theorem overlap (s : Prop) : ¬tasks «rav-huna» True s True ∧ (tasks «rav-huna» True s False ↔ ¬tasks «rav-huna» False s True) := by
  unfold tasks at *
  grind

theorem assistant (s m : Prop) : (tasks «rav-huna» False s m ∧ ¬tasks «rav-huna» True s m) ↔ ¬s := by
  unfold tasks at *
  grind

end Talmud.ServiceOverlap
