import VerifiedTalmud.Catalog

namespace Talmud.SouthernLamps
open Catalog
set_option autoImplicit false

def lamps (p : Person) (l r n : Nat) := p=«king-solomon» ∧ (l=5 ∧ r=5 ∧ n=l+r+1)

theorem center (l r n : Nat) (h : lamps «king-solomon» l r n) : n=11 ∧ 2*l+1=n ∧ 2*r+1=n := by
  unfold lamps at *
  grind

theorem kindled (l r n : Nat) (h : lamps «king-solomon» l r n) : n-1=l+r ∧ n-1=10 ∧ l<n-1 := by
  unfold lamps at *
  grind

end Talmud.SouthernLamps
