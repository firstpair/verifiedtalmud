import VerifiedTalmud.Catalog

namespace Talmud.FigCount
open Catalog
set_option autoImplicit false

def weight (p : Person) (l s n : Nat) := p=«rebbi-huna» ∧ (0<s ∧ s<l ∧ 0<n)

theorem advantage (l s n : Nat) (x : weight «rebbi-huna» l s n) : n*s<n*l := by
  exact Nat.mul_lt_mul_of_pos_left x.2.2.1 x.2.2.2

theorem count (l s n a b : Nat) (x : weight «rebbi-huna» l s n) (y : a*s=b*l) (q : b=n) : b<a := by
  have h := advantage l s n x
  have j : b*s<a*s := by grind
  exact Nat.lt_of_mul_lt_mul_right j

end Talmud.FigCount
