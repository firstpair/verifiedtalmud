import VerifiedTalmud.Catalog

namespace Talmud.FlourIncense
open Catalog
set_option autoImplicit false

def complete (h i f : Prop) := (h ∧ (i → f))

theorem difference (h i f : Prop) : (h ∧ ¬complete h i f) ↔ h ∧ i ∧ ¬f := by
  unfold complete at *
  grind

theorem exception (h f : Prop) (x : complete h False f) (y : ¬f) : ¬complete h True f ∧ complete h False False := by
  unfold complete at *
  grind

end Talmud.FlourIncense
