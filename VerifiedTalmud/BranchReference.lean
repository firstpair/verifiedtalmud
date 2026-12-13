import VerifiedTalmud.Catalog

namespace Talmud.BranchReference
open Catalog
set_option autoImplicit false

def height (p : Person) (b h : Nat) := p=«rav» ∧ (h=b+9)

theorem baseline (b h : Nat) (x : height «rav» b h) : (h=9 ↔ b=0) ∧ (h=18 ↔ b=9) := by
  unfold height at *
  grind

theorem shift (b h c r : Nat) (x : height «rav» b h) (y : height «rav» c r) : (h≤r ↔ b≤c) ∧ r-h=c-b := by
  unfold height at *
  grind

end Talmud.BranchReference
