import VerifiedTalmud.Catalog

namespace Talmud.HavdalaTally
open Catalog
set_option autoImplicit false

def tally (p : Person) (x n : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (n+2=7+x)

theorem restore (x n : Nat) (h : tally «rabbi-yehoshua-b-levi» x n) : (n=7 ↔ x=2) ∧ (x=1 → n=6) := by
  unfold tally at *
  grind

theorem deficit (x n : Nat) (h : tally «rabbi-yehoshua-b-levi» x n) (k : x≤2) : n≤7 ∧ 7-n=2-x := by
  unfold tally at *
  grind

end Talmud.HavdalaTally
