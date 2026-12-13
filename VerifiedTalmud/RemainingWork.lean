import VerifiedTalmud.Catalog

namespace Talmud.RemainingWork
open Catalog
set_option autoImplicit false

def estimate (p : Person) (r z : Nat) := p=«rabbi-dosa» ∧ ((r=2 ∨ r=3) ∧ z=2)

theorem invariance (r z : Nat) (x : estimate «rabbi-dosa» r z) : z≤r ∧ (z<r ↔ r=3) := by
  unfold estimate at *
  grind

theorem gap (r z : Nat) (x : estimate «rabbi-dosa» r z) : r-z≤1 ∧ (r+z=5 ↔ z<r) ∧ r+z<8 := by
  unfold estimate at *
  grind

end Talmud.RemainingWork
