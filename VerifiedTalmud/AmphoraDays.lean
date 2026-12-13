import VerifiedTalmud.Catalog

namespace Talmud.AmphoraDays
open Catalog
set_option autoImplicit false

def middle (p : Person) (d n : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (3<d ∧ d+3≤n)

theorem firstDay (n : Nat) : (middle «rabbi-yehoshua-b-levi» 4 n ↔ 7≤n) ∧ (n≤6 → ¬middle «rabbi-yehoshua-b-levi» 4 n) := by
  unfold middle at *
  grind

theorem symmetry (d n : Nat) (x : middle «rabbi-yehoshua-b-levi» d n) : middle «rabbi-yehoshua-b-levi» (n+1-d) n ∧ n≥7 ∧ d-3≤n-6 := by
  unfold middle at *
  grind

end Talmud.AmphoraDays
