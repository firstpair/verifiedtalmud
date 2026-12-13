import VerifiedTalmud.Catalog

namespace Talmud.HonorGesture
open Catalog
set_option autoImplicit false

def honor (p : Person) (g s : Prop) := p=«abaye» ∧ g ∧ ¬s

theorem counter (g s : Prop) (a : honor «abaye» g s) : ¬(g → s) ∧ ¬(¬s → ¬g) := by
  unfold honor at *
  grind

theorem delegate (g s : Prop) (x : honor «abaye» g s) (t : Prop) : ((g ∧ t → s) ↔ ¬t) := by
  unfold honor at *
  grind

end Talmud.HonorGesture
