import VerifiedTalmud.Catalog

namespace Talmud.RoyalReadings
open Catalog
set_option autoImplicit false

def readings (p : Person) (m a j : Nat) := p=«ahab» ∧ (m=55 ∧ a=85 ∧ j=103)

theorem closer (m a j : Nat) (h : readings «ahab» m a j) : m<a ∧ a<j ∧ j-a<a-m := by
  unfold readings at *
  grind

theorem overlap (m a j : Nat) (h : readings «ahab» m a j) (n : Nat) (x : n≤m) : n+(j-a)<a ∧ a-m=30 := by
  unfold readings at *
  grind

end Talmud.RoyalReadings
