import VerifiedTalmud.Catalog

namespace Talmud.NumberedTeachings
open Catalog
set_option autoImplicit false

def count (p : Person) (c t n : Nat) := p=«rabbi-abahu» ∧ (c≤1 ∧ t≤1 ∧ n=5*c+5*t)

theorem ambiguity (c t n : Nat) (h : count «rabbi-abahu» c t n) : n=5 ↔ c≠t := by
  unfold count at *
  grind

theorem sum (c t n : Nat) (x : count «rabbi-abahu» c t n) : n>5 ↔ c=1 ∧ t=1 := by
  unfold count at *
  grind

end Talmud.NumberedTeachings
