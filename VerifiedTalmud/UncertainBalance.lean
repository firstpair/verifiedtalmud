import VerifiedTalmud.Catalog

namespace Talmud.UncertainBalance
open Catalog
set_option autoImplicit false

def balance (p : Person) (a d u k : Nat) := p=«rava» ∧ (a=50 ∧ a+d+u=100 ∧ (k=1 ↔ u=0))

theorem amount (a d u k : Nat) (x : balance «rava» a d u k) : d+u=50 ∧ (k=1 ↔ d=50) := by
  unfold balance at *
  grind

theorem unknown (a d u k : Nat) (x : balance «rava» a d u k) (q : d=0) : u=a ∧ k≠1 ∧ a+u=100 := by
  unfold balance at *
  grind

end Talmud.UncertainBalance
