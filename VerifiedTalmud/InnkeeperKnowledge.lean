import VerifiedTalmud.Catalog

namespace Talmud.InnkeeperKnowledge
open Catalog
set_option autoImplicit false

def forecast (p : Person) (k d a : Prop) := p=«zeiri» ∧ ((k → d ∨ a) ∧ (a → k))

theorem test (k d a : Prop) (x : forecast «zeiri» k d a) (h : k) (q : ¬a) : d ∧ ¬(a ↔ d) := by
  unfold forecast at *
  grind

theorem countermodel (a : Prop) : (forecast «zeiri» True False a ∧ forecast «zeiri» True True a) ↔ a := by
  unfold forecast at *
  grind

end Talmud.InnkeeperKnowledge
