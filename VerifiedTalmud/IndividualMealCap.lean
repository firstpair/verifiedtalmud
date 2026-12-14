import VerifiedTalmud.Catalog

namespace Talmud.IndividualMealCap
open Catalog
set_option autoImplicit false

def quantity (p : Person) (n a m : Nat) := p=«rabbi-shimon-b-elazar» ∧ (m=2*min n a)

theorem small (n a m : Nat) (h : quantity «rabbi-shimon-b-elazar» n a m) : (m<2*a ↔ n<a) ∧ m≤2*n := by
  unfold quantity at *
  grind

theorem plateau (n a v m : Nat) (h : quantity «rabbi-shimon-b-elazar» n a m) (k : a≤n) (l : n≤v) : quantity «rabbi-shimon-b-elazar» v a m ∧ m=2*a := by
  unfold quantity at *
  grind

end Talmud.IndividualMealCap
