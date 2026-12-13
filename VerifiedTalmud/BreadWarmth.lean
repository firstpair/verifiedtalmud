import VerifiedTalmud.Catalog

namespace Talmud.BreadWarmth
open Catalog
set_option autoImplicit false

def preserved (p : Person) (a b : Nat) := p=«rabbi-yehoshua-b-levi» ∧ 0<a ∧ a=b

theorem loss (a b d : Nat) (h : preserved «rabbi-yehoshua-b-levi» a b) (x : d≤a) : b=a-d ↔ d=0 := by
  unfold preserved at *
  grind

theorem middle (a b c : Nat) (h : preserved «rabbi-yehoshua-b-levi» a c) (x : a≥b) (y : b≥c) : a=b ∧ b=c := by
  unfold preserved at *
  grind

end Talmud.BreadWarmth
