import VerifiedTalmud.Catalog

namespace Talmud.DetachableCover
open Catalog
set_option autoImplicit false

def division (p : Person) (d r : Prop) := p=«abaye» ∧ (d ∧ r)

theorem test (d : Prop) : (division «abaye» d True ∧ ¬ division «abaye» d False) ↔ d := by
  unfold division at *
  grind

theorem infer (d a b : Prop) (x : division «abaye» d a) (y : ¬ division «abaye» d b) : d ∧ a ∧ ¬b ∧ ¬ division «abaye» (¬d) a := by
  unfold division at *
  grind

end Talmud.DetachableCover
