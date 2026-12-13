import VerifiedTalmud.Catalog

namespace Talmud.UnknownParentage
open Catalog
set_option autoImplicit false

def reply (p : Person) (s k : Prop) := p=«rabban-gamliel» ∧ (¬s ∨ s ∧ ¬k)

theorem reduction (s k : Prop) : reply «rabban-gamliel» s k ↔ ¬(s ∧ k) := by
  unfold reply at *
  grind

theorem speaker (k : Prop) : (reply «rabban-gamliel» True k ∧ reply «rabban-gamliel» False k) ↔ ¬k := by
  unfold reply at *
  grind

end Talmud.UnknownParentage
