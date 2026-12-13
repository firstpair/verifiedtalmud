import VerifiedTalmud.Catalog

namespace Talmud.BridalSpan
open Catalog
set_option autoImplicit false

def duration (p : Person) (s w : Nat) := if p=«rav-huna» then 7*s+w else 0

theorem cohorts (s w : Nat) : duration «rav-huna» s w=s+w ↔ s=0 := by
  unfold duration at *
  grind

theorem recover (s w x y : Nat) (h : s+w=x+y) : duration «rav-huna» s w=duration «rav-huna» x y ↔ s=x ∧ w=y := by
  unfold duration at *
  grind

end Talmud.BridalSpan
