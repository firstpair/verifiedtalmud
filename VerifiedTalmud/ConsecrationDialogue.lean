import VerifiedTalmud.Catalog

namespace Talmud.ConsecrationDialogue
open Catalog
set_option autoImplicit false

def position (p : Person) (t o : Prop) := p=«shimon-bar-yochai» ∧ (¬o ∨ t)

theorem intermediate (t o : Prop) (h : position «shimon-bar-yochai» t o) : (¬(¬t ∧ ¬o) ∧ ¬(t ∧ o)) ↔ t ∧ ¬o := by
  unfold position at *
  grind

theorem distinguish : position «shimon-bar-yochai» False False ∧ position «shimon-bar-yochai» True False ∧ position «shimon-bar-yochai» True True ∧ ¬position «shimon-bar-yochai» False True := by
  unfold position at *
  grind

end Talmud.ConsecrationDialogue
