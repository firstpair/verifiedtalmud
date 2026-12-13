import VerifiedTalmud.Catalog

namespace Talmud.ServantLamp
open Catalog
set_option autoImplicit false

def prohibit (m r o : Prop) := ((¬m ∧ r) ∨ (m ∧ r ∧ o))

theorem fork (r o : Prop) : (prohibit False r o ∧ ¬ prohibit True r o) ↔ r ∧ ¬o := by
  unfold prohibit at *
  grind

theorem agreement (o : Prop) : (prohibit False True o ↔ prohibit True True o) ↔ o := by
  unfold prohibit at *
  grind

end Talmud.ServantLamp
