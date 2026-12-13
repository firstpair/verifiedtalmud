import VerifiedTalmud.Catalog

namespace Talmud.SingleEating
open Catalog
set_option autoImplicit false

def tally (p : Person) (s g : Nat) := p=«rabbi-meir» ∧ s≤4 ∧ g≤1

theorem all (s g : Nat) (h : tally «rabbi-meir» s g) : s+g=5 ↔ s=4 ∧ g=1 := by
  unfold tally at *
  grind

theorem four (s g : Nat) (h : tally «rabbi-meir» s g) (a : s+g=4) : (s=4 ∧ g=0) ∨ (s=3 ∧ g=1) := by
  unfold tally at *
  grind

end Talmud.SingleEating
