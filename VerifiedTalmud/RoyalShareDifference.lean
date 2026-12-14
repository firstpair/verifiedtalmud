import VerifiedTalmud.Catalog

namespace Talmud.RoyalShareDifference
open Catalog
set_option autoImplicit false

def allocation (p : Person) (t r k q : Nat) := p=«abaye» ∧ (k=t+q ∧ r=2*q)

theorem balance (t r k q : Nat) (x : allocation «abaye» t r k q) : k+q=t+r ∧ k-q=t := by
  unfold allocation at *
  grind

theorem identify (t r k q : Nat) (x : allocation «abaye» t r k q) : (k=q ↔ t=0) ∧ (k>2*q ↔ 2*t>r) := by
  unfold allocation at *
  grind

end Talmud.RoyalShareDifference
