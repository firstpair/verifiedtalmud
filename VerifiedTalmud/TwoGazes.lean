import VerifiedTalmud.Catalog

namespace Talmud.TwoGazes
open Catalog
set_option autoImplicit false

def reading (p : Person) (w t d : Prop) := p=«rabbi-nehorai» ∧ ((w ∧ t → ¬d) ∧ (¬w ∧ ¬t → d))

theorem agreement (w t : Prop) (x : w ↔ t) : (reading «rabbi-nehorai» w t True ↔ ¬w) ∧ (reading «rabbi-nehorai» w t False ↔ w) := by
  unfold reading at *
  grind

theorem mixed (w t : Prop) : (reading «rabbi-nehorai» w t True ∧ reading «rabbi-nehorai» w t False) ↔ (w ↔ ¬t) := by
  unfold reading at *
  grind

end Talmud.TwoGazes
