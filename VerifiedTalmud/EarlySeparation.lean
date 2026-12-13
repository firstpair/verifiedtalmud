import VerifiedTalmud.Catalog

namespace Talmud.EarlySeparation
open Catalog
set_option autoImplicit false

def periods (p : Person) (d n : Nat) := p=«rabbi-akiva» ∧ (n+1=2*(7-d) ∧ d≤7)

theorem early (d n : Nat) (h : periods «rabbi-akiva» d n) : n=5 ↔ d=4 := by
  unfold periods at *
  grind

theorem shift (d n m : Nat) (x : periods «rabbi-akiva» d n) (y : periods «rabbi-akiva» (d+1) m) : n=m+2 ∧ m % 2=1 := by
  unfold periods at *
  grind

end Talmud.EarlySeparation
