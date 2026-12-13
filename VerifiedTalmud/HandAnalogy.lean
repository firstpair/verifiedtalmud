import VerifiedTalmud.Catalog

namespace Talmud.HandAnalogy
open Catalog
set_option autoImplicit false

def derived (h w s : Prop) := (s ∨ h ∧ w)

theorem bridge (h w s : Prop) : (derived h w s ∧ ¬s) ↔ h ∧ w ∧ ¬s := by
  unfold derived at *
  grind

theorem loss (h s : Prop) : (derived h True s ∧ ¬ derived h False s) ↔ h ∧ ¬s := by
  unfold derived at *
  grind

end Talmud.HandAnalogy
