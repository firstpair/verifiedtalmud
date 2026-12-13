import VerifiedTalmud.Catalog

namespace Talmud.CountComparison
open Catalog
set_option autoImplicit false

def allocation (p : Person) (a b : Nat) := (p=«rabbi-abahu» ∧ a=2 ∧ b=1) ∨ (p=«abaye» ∧ a=1 ∧ b=2)

theorem sum (a b : Nat) (x : allocation «abaye» a b) : allocation «rabbi-abahu» b a ∧ a+b=3 := by
  have distinct : «rabbi-abahu» ≠ «abaye» := by decide
  unfold allocation at *
  grind

theorem diagnose (a b : Nat) (x : allocation «rabbi-abahu» a b ∨ allocation «abaye» a b) : (a>b ↔ allocation «rabbi-abahu» a b) ∧ a≠b := by
  have distinct : «rabbi-abahu» ≠ «abaye» := by decide
  unfold allocation at *
  grind

end Talmud.CountComparison
