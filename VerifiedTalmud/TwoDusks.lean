import VerifiedTalmud.Catalog

namespace Talmud.TwoDusks
open Catalog
set_option autoImplicit false

def span (p : Person) (a b n : Nat) := p=«rav-huna-b-r-yehoshua» ∧ (a≤1 ∧ b≤1 ∧ n+a=2+b)

theorem extremes (a b n : Nat) (h : span «rav-huna-b-r-yehoshua» a b n) : (n=1 ↔ a=1 ∧ b=0) ∧ (n=3 ↔ a=0 ∧ b=1) := by
  unfold span at *
  grind

theorem middle (a b n : Nat) (x : span «rav-huna-b-r-yehoshua» a b n) : (n=2 ↔ a=b) ∧ 1≤n ∧ n≤3 := by
  unfold span at *
  grind

end Talmud.TwoDusks
