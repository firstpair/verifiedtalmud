import VerifiedTalmud.Catalog

namespace Talmud.LinkedDates
open Catalog
set_option autoImplicit false

def sequence (p : Person) (a b c : Nat) := p=«rabbi-levi» ∧ b=a+1 ∧ c=b+1

theorem test (a b c : Nat) (h : a<b) (j : b<c) : sequence «rabbi-levi» a b c ↔ c=a+2 := by
  unfold sequence at *
  grind

theorem shared (a b c d : Nat) (h : sequence «rabbi-levi» a b c) (k : sequence «rabbi-levi» b c d) : d=a+3 ∧ ¬sequence «rabbi-levi» a c d := by
  unfold sequence at *
  grind

end Talmud.LinkedDates
