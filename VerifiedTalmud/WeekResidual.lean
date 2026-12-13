import VerifiedTalmud.Catalog

namespace Talmud.WeekResidual
open Catalog
set_option autoImplicit false

def count (p : Person) (d w r : Nat) := p=«abaye» ∧ d=7*w+r ∧ r<7

theorem unique (d w r x y : Nat) (h : count «abaye» d w r) (j : count «abaye» d x y) : w=x ∧ r=y := by
  unfold count at *
  grind

theorem roll (d w r : Nat) (h : count «abaye» d w r) : count «abaye» (d+1) (w+1) 0 ↔ r=6 := by
  unfold count at *
  grind

end Talmud.WeekResidual
