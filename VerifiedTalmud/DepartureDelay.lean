import VerifiedTalmud.Catalog

namespace Talmud.DepartureDelay
open Catalog
set_option autoImplicit false

def delay (p : Person) (t d : Nat) := p=«moses» ∧ (3≤d ∧ d≤t)

theorem conflict (t d : Nat) (x : delay «moses» t d) : 3≤t ∧ ¬delay «moses» 0 d := by
  unfold delay at *
  grind

theorem minimum (t : Nat) : (delay «moses» t 3 ∧ ¬delay «moses» t 4) ↔ t=3 := by
  unfold delay at *
  grind

end Talmud.DepartureDelay
