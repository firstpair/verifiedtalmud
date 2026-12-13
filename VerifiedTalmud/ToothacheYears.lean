import VerifiedTalmud.Catalog

namespace Talmud.ToothacheYears
open Catalog
set_option autoImplicit false

def residence (p : Person) (a b : Nat) := p=«jacob» ∧ (a+13+b=17)

theorem overlap (a b c d : Nat) (x : residence «jacob» a b) (y : residence «jacob» c d) : max a c +9≤min (a+13) (c+13) := by
  unfold residence at *
  grind

theorem sharp (a b : Nat) (x : residence «jacob» a b) : (13-a=9 ↔ b=0) ∧ (a=0 ↔ 13-b=9) := by
  unfold residence at *
  grind

end Talmud.ToothacheYears
