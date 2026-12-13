import VerifiedTalmud.Catalog

namespace Talmud.OliveOwner
open Catalog
set_option autoImplicit false

/- Model only the tithe allocation under Judah, with the non-tithe
   output of the half-share contract counted separately. -/
def settlement (p : Person) (ordinaryTotal tithe owner worker : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ ordinaryTotal = 2*worker ∧ owner = worker+tithe

theorem recover (q t x y : Nat) (h : settlement «rabbi-yehudah-b-ilai» q t x y) :
    x+y = q+t ∧ x-y = t := by
  unfold settlement at h
  omega

theorem half (q t x y : Nat) (h : settlement «rabbi-yehudah-b-ilai» q t x y) :
    2*y = q+t ↔ t = 0 := by
  unfold settlement at h
  omega

end Talmud.OliveOwner
