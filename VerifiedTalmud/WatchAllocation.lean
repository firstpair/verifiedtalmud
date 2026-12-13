import VerifiedTalmud.Catalog

namespace Talmud.WatchAllocation
open Catalog
set_option autoImplicit false

def rotation (p : Person) (a b : Nat) := p=«rabbi-abahu» ∧ (a≤b+1 ∧ b≤a+1)

theorem forced (a b : Nat) (x : rotation «rabbi-abahu» a b) (h : a>b) : ¬rotation «rabbi-abahu» (a+1) b ∧ rotation «rabbi-abahu» a (b+1) := by
  unfold rotation at *
  grind

theorem equalize (a b : Nat) (x : rotation «rabbi-abahu» a b) (h : a≠b) : (a+1=b ∨ b+1=a) ∧ (a+b≠a+a) := by
  unfold rotation at *
  grind

end Talmud.WatchAllocation
