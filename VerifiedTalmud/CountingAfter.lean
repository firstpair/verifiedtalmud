import VerifiedTalmud.Catalog

namespace Talmud.CountingAfter
open Catalog
set_option autoImplicit false

def sum (p : Person) (x n : Nat) := p=«rabbi-shimon-b-elazar» ∧ (n=30+30+x)

theorem alternatives (a b : Nat) (x : sum «rabbi-shimon-b-elazar» 30 a) (y : sum «rabbi-shimon-b-elazar» 60 b) : b-a=30 ∧ 3*b=4*a := by
  unfold sum at *
  grind

theorem unique (x n : Nat) (h : sum «rabbi-shimon-b-elazar» x n) : (n=90 ↔ x=30) ∧ (n=120 ↔ x=60) := by
  unfold sum at *
  grind

end Talmud.CountingAfter
