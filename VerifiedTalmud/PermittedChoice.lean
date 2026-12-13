import VerifiedTalmud.Catalog

namespace Talmud.PermittedChoice
open Catalog
set_option autoImplicit false

def reply (p : Person) (m a r : Prop) := p=«king-david» ∧ ((m → a) ∧ (m → r))

theorem compatible (m a r : Prop) (x : reply «king-david» m a r) (h : m) : a ∧ r ∧ ¬(a → ¬r) := by
  unfold reply at *
  grind

theorem scope (a r : Prop) : (reply «king-david» True a r ∧ reply «king-david» False a r) ↔ a ∧ r := by
  unfold reply at *
  grind

end Talmud.PermittedChoice
