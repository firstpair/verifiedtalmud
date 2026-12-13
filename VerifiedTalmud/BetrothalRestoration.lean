import VerifiedTalmud.Catalog

namespace Talmud.BetrothalRestoration
open Catalog
set_option autoImplicit false

def permitted (p : Person) (s t n : Prop) := p=«shimon-bar-yochai» ∧ (¬n ∧ (s ∨ t))

theorem gap (t n : Prop) : (permitted «shimon-bar-yochai» True t n ∧ ¬permitted «shimon-bar-yochai» False t n) ↔ ¬n ∧ ¬t := by
  unfold permitted at *
  grind

theorem release (s n : Prop) : (permitted «shimon-bar-yochai» s True n ∧ ¬permitted «shimon-bar-yochai» s False n) ↔ ¬s ∧ ¬n := by
  unfold permitted at *
  grind

end Talmud.BetrothalRestoration
