import VerifiedTalmud.Catalog

namespace Talmud.DaughterPriority
open Catalog
set_option autoImplicit false

def obstacle (p : Person) (m f s : Prop) := p=«shimon-bar-yochai» ∧ (¬m ∧ (f ∨ s))

theorem independent (m s : Prop) : (obstacle «shimon-bar-yochai» m True s ∧ obstacle «shimon-bar-yochai» m False s) ↔ ¬m ∧ s := by
  unfold obstacle at *
  grind

theorem incomplete (m f : Prop) : (obstacle «shimon-bar-yochai» m f True ∧ ¬ obstacle «shimon-bar-yochai» m f False) ↔ ¬m ∧ ¬f := by
  unfold obstacle at *
  grind

end Talmud.DaughterPriority
