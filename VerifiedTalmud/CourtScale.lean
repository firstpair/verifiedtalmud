import VerifiedTalmud.Catalog

namespace Talmud.CourtScale
open Catalog
set_option autoImplicit false

def capacity (p : Person) (n : Nat) := p=«rabbi-yishmael-b-elisha» ∧ (23≤n)

theorem shortage (n : Nat) : (3≤n ∧ ¬capacity «rabbi-yishmael-b-elisha» n) ↔ 3≤n ∧ n≤22 := by
  unfold capacity at *
  grind

theorem addition (n k : Nat) (x : 3≤n) (h : ¬capacity «rabbi-yishmael-b-elisha» n) : (capacity «rabbi-yishmael-b-elisha» (n+k) ↔ 23-n≤k) ∧ 23-n≤20 := by
  unfold capacity at *
  grind

end Talmud.CourtScale
