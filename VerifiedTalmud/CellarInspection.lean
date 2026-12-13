import VerifiedTalmud.Catalog

namespace Talmud.CellarInspection
open Catalog
set_option autoImplicit false

def inspect (w e : Prop) := (w ∧ e)

theorem designation (w : Prop) : (inspect w True ∧ ¬ inspect w False) ↔ w := by
  unfold inspect at *
  grind

theorem comparison (e f : Prop) : (inspect True e ↔ inspect True f) ↔ (e ↔ f) := by
  unfold inspect at *
  grind

end Talmud.CellarInspection
