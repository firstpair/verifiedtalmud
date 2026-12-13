import VerifiedTalmud.Catalog

namespace Talmud.PaternalTerm
open Catalog
set_option autoImplicit false

def designation (p : Person) (m s : Prop) := p=«shimon-bar-yochai» ∧ (m ↔ s)

theorem contrast (m s n t : Prop) (a : designation «shimon-bar-yochai» m s) (b : designation «shimon-bar-yochai» n t) : (¬(s ↔ t) ↔ ¬(m ↔ n)) := by
  unfold designation at *
  grind

theorem siblings (m s : Prop) (x : designation «shimon-bar-yochai» m s) : designation «shimon-bar-yochai» (¬m) (¬s) ∧ ¬ designation «shimon-bar-yochai» (¬m) s := by
  unfold designation at *
  grind

end Talmud.PaternalTerm
