import VerifiedTalmud.Catalog

namespace Talmud.BloodInference
open Catalog
set_option autoImplicit false

def counts (p : Person) (n : Nat) (z : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((z ∧ n=3) ∨ (¬z ∧ n=2))

theorem third (n : Nat) (z : Prop) (h : counts «rabbi-yehudah-b-ilai» n z) : n>2 ↔ z := by
  unfold counts at *
  grind

theorem difference (m n : Nat) (h : counts «rabbi-yehudah-b-ilai» n True) (k : counts «rabbi-yehudah-b-ilai» m False) : n=m+1 ∧ m>1 := by
  unfold counts at *
  grind

end Talmud.BloodInference
