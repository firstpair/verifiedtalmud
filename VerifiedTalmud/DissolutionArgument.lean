import VerifiedTalmud.Catalog

namespace Talmud.DissolutionArgument
open Catalog
set_option autoImplicit false

def caseOf (p : Person) (h d o : Prop) := p=«shimon-bar-yochai» ∧ ((h → o) ∧ (o → d))

theorem challenge (h d o : Prop) (x : caseOf «shimon-bar-yochai» h d o) (a : h) : d ∧ ¬(o ∧ ¬d) := by
  unfold caseOf at *
  grind

theorem merger (h d : Prop) : (caseOf «shimon-bar-yochai» h d True ∨ caseOf «shimon-bar-yochai» h d False) ↔ (h → d) := by
  unfold caseOf at *
  grind

end Talmud.DissolutionArgument
