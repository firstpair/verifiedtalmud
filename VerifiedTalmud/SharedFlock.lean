import VerifiedTalmud.Catalog

namespace Talmud.SharedFlock
open Catalog

/- SOURCE: Chullin 135b:5–6.
MODELING: Use the alternative reading of Ilai. Compare lack of sole ownership with the Rabbis' test of whether the partner is also obligated. -/

def sole (p : Person) (partner : Prop) := p=«rabbi-ilai-(i)» ∧ ¬partner

def eligible (partner : Prop) (bound : Prop) := ¬partner ∨ bound

theorem disputedOwnership (partner : Prop) (bound : Prop) : ¬(sole «rabbi-ilai-(i)» partner ↔ eligible partner bound) ↔ partner ∧ bound := by
  unfold sole eligible at *
  grind

theorem sharedExemption (partner : Prop) (bound : Prop) : ¬sole «rabbi-ilai-(i)» partner ∧ ¬eligible partner bound ↔ partner ∧ ¬bound := by
  unfold sole eligible at *
  grind

end Talmud.SharedFlock
