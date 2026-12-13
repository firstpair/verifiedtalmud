import VerifiedTalmud.Catalog

namespace Talmud.DesignationWindow
open Catalog
set_option autoImplicit false

def window (p : Person) (d e t : Nat) := p=«rabbi-yose-b-yehudah» ∧ (d+t≤e)

theorem latest (d e t : Nat) (h : window «rabbi-yose-b-yehudah» d e t) (k : ¬window «rabbi-yose-b-yehudah» (d+1) e t) : d+t=e ∧ e-t=d := by
  unfold window at *
  grind

theorem delayed (d e t h : Nat) (x : window «rabbi-yose-b-yehudah» d e t) : ¬window «rabbi-yose-b-yehudah» (d+h) e t ↔ e-(d+t)<h := by
  unfold window at *
  grind

end Talmud.DesignationWindow
