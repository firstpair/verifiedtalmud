import VerifiedTalmud.Catalog

namespace Talmud.MiscarriageTestimony
open Catalog
set_option autoImplicit false

def count (p : Person) (a b n : Nat) := p=«rabbi-yitzhak-b-elazar» ∧ (a=2 ∧ b=3 ∧ n=b)

theorem critical (a b n t : Nat) (h : count «rabbi-yitzhak-b-elazar» a b n) : (a<t ∧ t≤n) ↔ t=3 := by
  unfold count at *
  grind

theorem margin (a b n k : Nat) (h : count «rabbi-yitzhak-b-elazar» a b n) : (3≤a+k ↔ 0<k) ∧ n-a=1 := by
  unfold count at *
  grind

end Talmud.MiscarriageTestimony
