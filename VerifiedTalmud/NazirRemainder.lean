import VerifiedTalmud.Catalog

namespace Talmud.NazirRemainder
open Catalog
set_option autoImplicit false

def hair (p : Person) (n r : Nat) := p=«rabbi-elazar-b-pedat» ∧ (r≤n ∧ 2*r<n)

theorem difference (n r : Nat) (x : hair «rabbi-elazar-b-pedat» n r) (a : 2≤r) : 5≤n ∧ n-r>r := by
  unfold hair at *
  grind

theorem boundary (n : Nat) : hair «rabbi-elazar-b-pedat» n 2 ↔ 5≤n := by
  unfold hair at *
  grind

end Talmud.NazirRemainder
