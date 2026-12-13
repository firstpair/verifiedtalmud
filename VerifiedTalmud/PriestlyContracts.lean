import VerifiedTalmud.Catalog

namespace Talmud.PriestlyContracts
open Catalog
set_option autoImplicit false

def original (p : Person) (v w : Nat) := if p=«rav-ashi» then 400*v+100*w else 0

theorem equal (v w x y : Nat) (hx : v≤x) : original «rav-ashi» v w=original «rav-ashi» x y ↔ w=y+4*(x-v) := by
  unfold original at *
  grind

theorem recover (v w x y : Nat) (n : v+w=x+y) (t : original «rav-ashi» v w=original «rav-ashi» x y) : v=x ∧ w=y := by
  unfold original at *
  grind

end Talmud.PriestlyContracts
