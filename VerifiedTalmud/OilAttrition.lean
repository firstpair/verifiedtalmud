import VerifiedTalmud.Catalog

namespace Talmud.OilAttrition
open Catalog
set_option autoImplicit false

def stock (p : Person) (c a r u : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (c+a+r+u≤12)

theorem reserve (c a r u : Nat) (h : stock «rabbi-yehudah-b-ilai» c a r u) (x : 0<c+a+r) : u<12 ∧ 12-u≥c+a+r := by
  unfold stock at *
  grind

theorem seven (c a r : Nat) (h : stock «rabbi-yehudah-b-ilai» c a r 7) : c+a+r≤5 ∧ ¬stock «rabbi-yehudah-b-ilai» c a r 14 := by
  unfold stock at *
  grind

end Talmud.OilAttrition
