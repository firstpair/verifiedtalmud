import VerifiedTalmud.Catalog

namespace Talmud.SuddenVisitors
open Catalog
set_option autoImplicit false

def visit (p : Person) (s r : Prop) (d : Nat) := p=«rabbi-shimon-shezuri» ∧ (s ∨ r ∨ 3≤d)

theorem immediate (s r : Prop) : (visit «rabbi-shimon-shezuri» s r 0 ∧ visit «rabbi-shimon-shezuri» s False 0) ↔ s := by
  unfold visit at *
  grind

theorem delay (s r : Prop) (d : Nat) : (¬visit «rabbi-shimon-shezuri» s r d ∧ visit «rabbi-shimon-shezuri» s r (d+1)) ↔ ¬s ∧ ¬r ∧ d=2 := by
  unfold visit at *
  grind

end Talmud.SuddenVisitors
