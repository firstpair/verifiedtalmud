import VerifiedTalmud.Catalog

namespace Talmud.FestivalNeighbor
open Catalog
set_option autoImplicit false

def adjacent (p : Person) (f s : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (s=f+1)

theorem oneStep (f s : Nat) (h : adjacent «rabbi-yehoshua-b-levi» f s) : ¬adjacent «rabbi-yehoshua-b-levi» f (s+1) ∧ ¬adjacent «rabbi-yehoshua-b-levi» (f+1) s ∧ adjacent «rabbi-yehoshua-b-levi» (f+1) (s+1) := by
  unfold adjacent at *
  grind

theorem earlier (t f s : Nat) (h : adjacent «rabbi-yehoshua-b-levi» f s) (k : t+1=f) : s=t+2 ∧ ¬adjacent «rabbi-yehoshua-b-levi» t s ∧ adjacent «rabbi-yehoshua-b-levi» t f := by
  unfold adjacent at *
  grind

end Talmud.FestivalNeighbor
