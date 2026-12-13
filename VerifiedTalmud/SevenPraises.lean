import VerifiedTalmud.Catalog

namespace Talmud.SevenPraises
open Catalog
set_option autoImplicit false

def praises (p : Person) (d n : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (d+n=7)

theorem uneven (d n : Nat) (x : praises «rabbi-yehoshua-b-levi» d n) : d≠n ∧ (d≥4 ∨ n≥4) := by
  unfold praises at *
  grind

theorem closest (d n : Nat) (x : praises «rabbi-yehoshua-b-levi» d n) (a : d≤n+1) (b : n≤d+1) : (d=3 ∧ n=4) ∨ (d=4 ∧ n=3) := by
  unfold praises at *
  grind

end Talmud.SevenPraises
