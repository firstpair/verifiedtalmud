import VerifiedTalmud.Catalog

namespace Talmud.PreservationEvidence
open Catalog
set_option autoImplicit false

def observation (p : Person) (e d v : Prop) := p=«abaye» ∧ ((v ↔ e ∧ ¬d))

theorem absence (e d v : Prop) (x : observation «abaye» e d v) (a : ¬v) : ¬e ∨ d := by
  unfold observation at *
  grind

theorem secured (e d v : Prop) (x : observation «abaye» e d v) (a : ¬d) : v ↔ e := by
  unfold observation at *
  grind

end Talmud.PreservationEvidence
