import VerifiedTalmud.Catalog

namespace Talmud.RagStatus
open Catalog
set_option autoImplicit false

def classification (p : Person) (u s : Prop) := p=«rabbi-akiva» ∧ ((s ↔ u))

theorem diagnostic (u s : Prop) (h : classification «rabbi-akiva» u s) : (s → u ∧ ¬classification «rabbi-akiva» False s) ∧ (¬s → ¬u ∧ ¬classification «rabbi-akiva» True s) := by
  unfold classification at *
  grind

theorem neither (s : Prop) : ¬(classification «rabbi-akiva» True s ∧ classification «rabbi-akiva» False s) ∧ (classification «rabbi-akiva» True s ∨ classification «rabbi-akiva» False s) := by
  unfold classification at *
  grind

end Talmud.RagStatus
