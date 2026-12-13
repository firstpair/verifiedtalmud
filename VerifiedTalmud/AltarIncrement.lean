import VerifiedTalmud.Catalog

namespace Talmud.AltarIncrement
open Catalog
set_option autoImplicit false

def arrangements (p : Person) (d y t : Nat) := p=«rabbi-meir» ∧ (y≤d ∧ t=4*(d-y)+5*y)

theorem recover (d y t : Nat) (h : arrangements «rabbi-meir» d y t) : t=4*d+y ∧ y=t-4*d := by
  unfold arrangements at *
  grind

theorem limits (d y t : Nat) (h : arrangements «rabbi-meir» d y t) : 4*d≤t ∧ t≤5*d ∧ (t=5*d ↔ y=d) := by
  unfold arrangements at *
  grind

end Talmud.AltarIncrement
