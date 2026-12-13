import VerifiedTalmud.Catalog

namespace Talmud.MedianGate
open Catalog
set_option autoImplicit false

def gates (p : Person) (m o u : Nat) := p=«rava» ∧ (m+o+u=7 ∧ m≤1 ∧ o=4 ∧ u=2)

theorem omission (m o u : Nat) (x : gates «rava» m o u) : m=1 ∧ o+u=6 ∧ o+u+m≠6 := by
  unfold gates at *
  grind

theorem ambiguity (m o u : Nat) (x : gates «rava» m o u) : o-1+m+u=6 ∧ o+m+(u-1)=6 := by
  unfold gates at *
  grind

end Talmud.MedianGate
