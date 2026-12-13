import VerifiedTalmud.Catalog

namespace Talmud.PursuitCount
open Catalog
set_option autoImplicit false

def pursuit (p : Person) (n q : Nat) := p=«rabbi-yose-b-chanina» ∧ (q≤n ∧ 3≤q)

theorem insufficient (n q : Nat) (x : pursuit «rabbi-yose-b-chanina» n q) : 3≤n ∧ (n=3 → q=n) := by
  unfold pursuit at *
  grind

theorem discount (n r : Nat) (h : r≤n) : pursuit «rabbi-yose-b-chanina» n (n-r) ↔ 3+r≤n := by
  unfold pursuit at *
  grind

end Talmud.PursuitCount
