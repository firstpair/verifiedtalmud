import VerifiedTalmud.Catalog

namespace Talmud.DualSuspicion
open Catalog
set_option autoImplicit false

def stages (d : Nat) (f w : Prop) := ((f ↔ 60≤d) ∧ (w ↔ 120≤d))

theorem gap (d : Nat) (f w : Prop) (x : stages d f w) : (f ∧ ¬w ↔ d≥60 ∧ d<120) ∧ (w → f) := by
  unfold stages at *
  grind

theorem remaining (d : Nat) (x : stages d True False) : 0<120-d ∧ 120-d≤60 ∧ d-60+(120-d)=60 := by
  unfold stages at *
  grind

end Talmud.DualSuspicion
