import VerifiedTalmud.Catalog

namespace Talmud.MatWidth
open Catalog
set_option autoImplicit false

def division (p : Person) (a b m : Nat) := p=«abaye» ∧ (a+b+m=8 ∧ 0<m)

theorem widths (a b m : Nat) (x : division «abaye» a b m) : a<4 ∨ b<4 := by
  unfold division at *
  grind

theorem centered (a b m : Nat) (x : division «abaye» a b m) (h : a=b) : a≤3 ∧ b≤3 ∧ 2≤m := by
  unfold division at *
  grind

end Talmud.MatWidth
