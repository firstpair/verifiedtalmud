import VerifiedTalmud.Catalog

namespace Talmud.CourtCapacity
open Catalog
set_option autoImplicit false

def seat (p : Person) (n : Nat) := p=«rabbi-yishmael-b-elisha» ∧ (23≤n)

theorem shortage (n : Nat) (h : 3≤n) (x : ¬seat «rabbi-yishmael-b-elisha» n) : 1≤23-n ∧ 23-n≤20 := by
  unfold seat at *
  grind

theorem supplement (n k : Nat) (h : ¬seat «rabbi-yishmael-b-elisha» n) : seat «rabbi-yishmael-b-elisha» (n+k) ↔ k≥23-n := by
  unfold seat at *
  grind

end Talmud.CourtCapacity
