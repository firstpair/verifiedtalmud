import VerifiedTalmud.Catalog

namespace Talmud.LossCondition
open Catalog
set_option autoImplicit false

def qualifies (s w l : Prop) := (w ∧ (s ∨ l))

theorem gap (w l : Prop) : (qualifies True w l ∧ ¬qualifies False w l) ↔ w ∧ ¬l := by
  unfold qualifies at *
  grind

theorem common (w l : Prop) (x : qualifies False w l) : qualifies True w l ∧ ¬qualifies False w (¬l) := by
  unfold qualifies at *
  grind

end Talmud.LossCondition
