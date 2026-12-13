import VerifiedTalmud.Catalog

namespace Talmud.PickledTiming
open Catalog
set_option autoImplicit false

def baraita (g t d : Prop) := (¬g ∧ t ∧ d)

theorem time (g d : Prop) : (baraita g True d ∧ ¬baraita g False d) ↔ ¬g ∧ d := by
  unfold baraita at *
  grind

theorem category (t d : Prop) : ¬baraita True t d ∧ (baraita False t d ↔ t ∧ d) := by
  unfold baraita at *
  grind

end Talmud.PickledTiming
