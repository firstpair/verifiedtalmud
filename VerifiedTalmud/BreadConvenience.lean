import VerifiedTalmud.Catalog

namespace Talmud.BreadConvenience
open Catalog
set_option autoImplicit false

def benefit (p : Person) (a e : Nat) := p=«rava» ∧ ((a=0 ∨ a=4) ∧ 4≤a+e)

theorem cost (a e : Nat) (h : benefit «rava» a e) (x : e<4) : a=4 := by
  unfold benefit at *
  grind

theorem counter (e : Nat) : benefit «rava» 0 e ↔ 4≤e := by
  unfold benefit at *
  grind

end Talmud.BreadConvenience
