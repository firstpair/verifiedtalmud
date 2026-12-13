import VerifiedTalmud.Catalog

namespace Talmud.ContinuousMatter
open Catalog
set_option autoImplicit false

def night (p : Person) (s c v : Prop) := p=«shmuel-(amora)» ∧ ((v ↔ s ∨ c))

theorem evidence (s c v : Prop) (x : night «shmuel-(amora)» s c v) : (v ∧ ¬c ↔ s ∧ ¬c) ∧ (¬v → ¬s ∧ ¬c) := by
  unfold night at *
  grind

theorem silence (s : Prop) : night «shmuel-(amora)» s True True ∧ (night «shmuel-(amora)» s False True ↔ s) := by
  unfold night at *
  grind

end Talmud.ContinuousMatter
