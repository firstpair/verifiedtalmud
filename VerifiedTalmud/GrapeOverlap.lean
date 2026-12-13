import VerifiedTalmud.Catalog

namespace Talmud.GrapeOverlap
open Catalog
set_option autoImplicit false

def total (p : Person) (s n : Nat) := p=«rava» ∧ 1≤s ∧ s≤2 ∧ n=s+1

theorem combined (a b n : Nat) (x : total «rava» 1 a) (y : total «rava» 1 b) (z : total «rava» 2 n) : a+b=n+1 ∧ n=3 := by
  unfold total at *
  grind

theorem recognize (s n : Nat) (x : total «rava» s n) : (n=2 ↔ s=1) ∧ (n=3 ↔ s=2) := by
  unfold total at *
  grind

end Talmud.GrapeOverlap
