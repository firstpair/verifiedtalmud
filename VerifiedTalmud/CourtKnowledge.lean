import VerifiedTalmud.Catalog

namespace Talmud.CourtKnowledge
open Catalog
set_option autoImplicit false

def excluded (p : Person) (k s : Prop) := p=«rabbi-akiva» ∧ (k ∨ s)

theorem newCase (k s : Prop) : (excluded «rabbi-akiva» k s ∧ ¬k) ↔ ¬k ∧ s := by
  unfold excluded at *
  grind

theorem failure (k s : Prop) : ¬excluded «rabbi-akiva» k s ↔ ¬k ∧ ¬s := by
  unfold excluded at *
  grind

end Talmud.CourtKnowledge
