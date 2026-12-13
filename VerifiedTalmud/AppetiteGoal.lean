import VerifiedTalmud.Catalog

namespace Talmud.AppetiteGoal
open Catalog
set_option autoImplicit false

def improved (p : Person) (a b c : Nat) := p=«rava» ∧ b+c>a

theorem margin (a b c : Nat) (h : b≤a) : improved «rava» a b c ↔ a-b<c := by
  unfold improved at *
  grind

theorem cost (a b c k : Nat) (h : improved «rava» a b c) : improved «rava» (a+k) b c ↔ k<b+c-a := by
  unfold improved at *
  grind

end Talmud.AppetiteGoal
