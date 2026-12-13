import VerifiedTalmud.Catalog

namespace Talmud.StudentCouncil
open Catalog
set_option autoImplicit false

def share (p : Person) (s o r : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (o≤s ∧ o≤10 ∧ r=10+(s-o))

theorem addition (s o r : Nat) (h : share «rabbi-yehoshua-b-levi» s o r) : r-10=s-o ∧ (r=10 ↔ o=s) := by
  unfold share at *
  grind

theorem student (o r : Nat) (x : share «rabbi-yehoshua-b-levi» 1 o r) : (r=11 ↔ o=0) ∧ (r=10 ↔ o=1) := by
  unfold share at *
  grind

end Talmud.StudentCouncil
