import VerifiedTalmud.Catalog

namespace Talmud.PartialMajority
open Catalog
set_option autoImplicit false

def tests (p : Person) (a b c d : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a≤b ∧ c≤d ∧ b<2*a)

theorem excess (a b c d : Nat) (h : tests «rabbi-yehudah-b-ilai» a b c d) : (b+d<2*(a+c) ↔ d<(2*a-b)+2*c) := by
  unfold tests at *
  grind

theorem separate : tests «rabbi-yehudah-b-ilai» 2 3 0 3 ∧ ¬(3+3<2*(2+0)) ∧ ¬tests «rabbi-yehudah-b-ilai» 1 3 3 3 ∧ 3+3<2*(1+3) := by
  unfold tests at *
  grind

end Talmud.PartialMajority
