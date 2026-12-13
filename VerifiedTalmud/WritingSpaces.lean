import VerifiedTalmud.Catalog

namespace Talmud.WritingSpaces
open Catalog
set_option autoImplicit false

def delivered (p : Person) (i s u : Prop) := p=«rabbi-yirmeyah» ∧ (i ∧ (¬u ∨ s))

theorem test (i s : Prop) : (delivered «rabbi-yirmeyah» i s False ∧ ¬ delivered «rabbi-yirmeyah» i s True) ↔ i ∧ ¬s := by
  unfold delivered at *
  grind

theorem neutral (i u : Prop) : (delivered «rabbi-yirmeyah» i True u ∧ ¬ delivered «rabbi-yirmeyah» i False u) ↔ i ∧ u := by
  unfold delivered at *
  grind

end Talmud.WritingSpaces
