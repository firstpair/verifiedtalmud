import VerifiedTalmud.Catalog

namespace Talmud.SequenceNotice
open Catalog
set_option autoImplicit false

def order (p : Person) (c s w : Prop) := p=«abaye» ∧ ((c ↔ ¬s) ∧ (w ↔ s))

theorem distinguish (c s w : Prop) (x : order «abaye» c s w) : (c ↔ ¬w) ∧ ¬(c ↔ s) := by
  unfold order at *
  grind

theorem recover (c w : Prop) : (order «abaye» c True w ∨ order «abaye» c False w) ↔ ¬(c ↔ w) := by
  unfold order at *
  grind

end Talmud.SequenceNotice
