import VerifiedTalmud.Catalog

namespace Talmud.RampAndWater
open Catalog
set_option autoImplicit false

def comparison (p : Person) (j k r w : Prop) := p=«rabban-gamliel» ∧ ((r ↔ ¬j) ∧ (w ↔ ¬j ∧ ¬k))

theorem gap (j k r w : Prop) (h : comparison «rabban-gamliel» j k r w) : (w → r) ∧ (r≠w ↔ ¬j ∧ k) := by
  unfold comparison at *
  grind

theorem practice (j k r w : Prop) (h : comparison «rabban-gamliel» j k r w) (l : r) : ¬j ∧ (¬w ↔ k) := by
  unfold comparison at *
  grind

end Talmud.RampAndWater
