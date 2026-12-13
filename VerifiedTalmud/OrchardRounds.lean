import VerifiedTalmud.Catalog

namespace Talmud.OrchardRounds
open Catalog
set_option autoImplicit false

def rotation (p : Person) (a b c : Nat) := p=«abaye» ∧ (a=10 ∧ b=10 ∧ c=10)

theorem exhaust (a b c : Nat) (x : rotation «abaye» a b c) : a+b+c=30 ∧ a+b<30 := by
  unfold rotation at *
  grind

theorem repeatTree (a b c r : Nat) (x : rotation «abaye» a b c) (h : r≤a+b+c) : a+b+c-r=30 ↔ r=0 := by
  unfold rotation at *
  grind

end Talmud.OrchardRounds
