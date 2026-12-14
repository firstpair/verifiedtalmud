import VerifiedTalmud.Catalog

namespace Talmud.SunCycleSpacing
open Catalog
set_option autoImplicit false

def returnYear (p : Person) (a y k : Nat) := p=«abaye» ∧ (y=a+28*k)

theorem distance (a y k z l : Nat) (x : returnYear «abaye» a y k) (h : returnYear «abaye» a z l) (p : y<z) : 28≤z-y ∧ z-y=28*(l-k) := by
  unfold returnYear at *
  grind

theorem between (a y k z l : Nat) (x : returnYear «abaye» a y k) (h : returnYear «abaye» a z l) (p : y≤z) (q : z<y+28) : y=z ∧ k=l := by
  unfold returnYear at *
  grind

end Talmud.SunCycleSpacing
