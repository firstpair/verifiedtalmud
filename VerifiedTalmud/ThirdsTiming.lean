import VerifiedTalmud.Catalog

namespace Talmud.ThirdsTiming
open Catalog
set_option autoImplicit false

def thirds (p : Person) (d a b : Nat) := p=«rabbi-yose-b-yehudah» ∧ (d>0 ∧ a=d ∧ b=d+d)

theorem majority (d a b : Nat) (h : thirds «rabbi-yose-b-yehudah» d a b) : b>a ∧ 2*b>a+b ∧ b< a+b := by
  unfold thirds at *
  grind

theorem shortfall (d a b : Nat) (h : thirds «rabbi-yose-b-yehudah» d a b) : 2*a<a+b ∧ b-a=d ∧ a+b=3*d := by
  unfold thirds at *
  grind

end Talmud.ThirdsTiming
