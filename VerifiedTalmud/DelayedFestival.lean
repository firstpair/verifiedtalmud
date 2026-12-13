import VerifiedTalmud.Catalog

namespace Talmud.DelayedFestival
open Catalog
set_option autoImplicit false

def deadline (p : Person) (n : Nat) (d v : Prop) := p=«rabbi-abba» ∧ ((v → 3≤n) ∧ (d → n<3))

theorem challenge (n : Nat) (d v : Prop) (x : deadline «rabbi-abba» n d v) (h : d) : ¬v ∧ n≤2 := by
  unfold deadline at *
  grind

theorem boundary (n k : Nat) (h : n<3) : (deadline «rabbi-abba» (n+k) False True ↔ 3-n≤k) ∧ ¬deadline «rabbi-abba» n False True := by
  unfold deadline at *
  grind

end Talmud.DelayedFestival
