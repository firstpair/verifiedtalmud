import VerifiedTalmud.Catalog

namespace Talmud.AscentForty
open Catalog
set_option autoImplicit false

def ascent (p : Person) (r a d t : Nat) := p=«moses» ∧ ((r=6 ∨ r=7) ∧ a=7 ∧ d+24=40 ∧ t=d+1)

theorem down (r a d t : Nat) (x : ascent «moses» r a d t) : t=17 ∧ d=16 ∧ a≤t := by
  unfold ascent at *
  grind

theorem delay (r a d t : Nat) (x : ascent «moses» r a d t) : (a-r=1 ↔ r=6) ∧ (a=r ↔ r=7) ∧ a-r≤1 := by
  unfold ascent at *
  grind

end Talmud.AscentForty
