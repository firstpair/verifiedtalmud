import VerifiedTalmud.Catalog

namespace Talmud.ReleasedWhole
open Catalog
set_option autoImplicit false

def release (p : Person) (t r : Nat) := p=«rabbi-akiva» ∧ (0<r → r=t)

theorem residual (t r : Nat) (x : release «rabbi-akiva» t r) (h : r<t) : r=0 ∧ 0<t := by
  unfold release at *
  grind

theorem one (t r : Nat) (x : release «rabbi-akiva» t r) (h : 1≤r) : t≤r ∧ (release «rabbi-akiva» t 1 ↔ t=1) := by
  unfold release at *
  grind

end Talmud.ReleasedWhole
