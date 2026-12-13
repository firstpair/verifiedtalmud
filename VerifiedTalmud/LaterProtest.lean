import VerifiedTalmud.Catalog

namespace Talmud.LaterProtest
open Catalog
set_option autoImplicit false

def allowed (p : Person) (e t : Nat) := p=«rav» ∧ (t<e)

theorem gap (e t d : Nat) (x : allowed «rav» e t) : ¬ allowed «rav» e (t+d) ↔ e-t≤d := by
  unfold allowed at *
  grind

theorem retroactive (e t u : Nat) (x : allowed «rav» e t) (y : ¬allowed «rav» e u) : t<u ∧ e≤u ∧ e-t≤u-t := by
  unfold allowed at *
  grind

end Talmud.LaterProtest
