import VerifiedTalmud.Catalog

namespace Talmud.SummonsRoutes
open Catalog
set_option autoImplicit false

def delivery (t d : Prop) := (¬t ∧ ¬d)

theorem defeat (t d : Prop) : ¬delivery t d ↔ t ∨ d := by
  unfold delivery at *
  grind

theorem redundancy (t : Prop) : ¬delivery t True ∧ (delivery t False ↔ ¬t) := by
  unfold delivery at *
  grind

end Talmud.SummonsRoutes
