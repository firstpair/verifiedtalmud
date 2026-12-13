import VerifiedTalmud.Catalog

namespace Talmud.CompanionsRestriction
open Catalog
set_option autoImplicit false

def presence (n : Nat) := (2≤n)

theorem pair (a b : Nat) (x : ¬ presence a) (y : ¬ presence b) : (presence (a+b) ↔ a=1 ∧ b=1) := by
  unfold presence at *
  grind

theorem departure (n : Nat) (x : presence n) : (¬ presence (n-1) ↔ n=2) ∧ 1≤n-1 := by
  unfold presence at *
  grind

end Talmud.CompanionsRestriction
