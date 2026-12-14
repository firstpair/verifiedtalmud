import VerifiedTalmud.Catalog

namespace Talmud.HandAndProjections
open Catalog
set_option autoImplicit false

def visible (n h l : Nat) := (0<l ∧ l+h<n)

theorem ends (n h l : Nat) (x : visible n h l) : h+2≤n ∧ 0<n-(h+l) := by
  unfold visible at *
  grind

theorem minimum (n h : Nat) : visible n h 1 ↔ h+2≤n := by
  unfold visible at *
  grind

end Talmud.HandAndProjections
