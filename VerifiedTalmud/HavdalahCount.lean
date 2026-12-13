import VerifiedTalmud.Catalog

namespace Talmud.HavdalahCount
open Catalog
set_option autoImplicit false

def separate (p : Person) (n t r : Nat) := p=«rabbi-akiva» ∧ (n+1=t+r ∧ r≤n)

theorem required (n t r : Nat) (h : separate «rabbi-akiva» n t r) (x : t=n) : r=1 ∧ t+1=n+r := by
  unfold separate at *
  grind

theorem occasions (a b : Nat) (h : separate «rabbi-akiva» 18 a 0) (k : separate «rabbi-akiva» 7 b 0) : a=19 ∧ b=8 ∧ a-b=11 := by
  unfold separate at *
  grind

end Talmud.HavdalahCount
