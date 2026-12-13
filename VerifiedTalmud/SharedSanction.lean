import VerifiedTalmud.Catalog

namespace Talmud.SharedSanction
open Catalog
set_option autoImplicit false

def counts (p : Person) (a b n : Nat) := p=«rabbi-abahu» ∧ (a≤1 ∧ b≤1 ∧ n=a+b)

theorem doubling (a b n : Nat) (x : counts «rabbi-abahu» a b n) : n>1 ↔ a=1 ∧ b=1 := by
  unfold counts at *
  grind

theorem ambiguity (n : Nat) : (counts «rabbi-abahu» 1 0 n ∧ counts «rabbi-abahu» 0 1 n) ↔ n=1 := by
  unfold counts at *
  grind

end Talmud.SharedSanction
