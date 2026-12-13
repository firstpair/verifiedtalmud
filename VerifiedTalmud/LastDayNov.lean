import VerifiedTalmud.Catalog

namespace Talmud.LastDayNov
open Catalog
set_option autoImplicit false

def journey (p : Person) (a k : Nat) := p=«rav-huna» ∧ (0<a ∧ a+k=10)

theorem deadline (a k : Nat) (x : journey «rav-huna» a k) : (a≤1 ↔ k=9) ∧ k<10 := by
  unfold journey at *
  grind

theorem slack (a k d : Nat) (x : journey «rav-huna» a k) : a+d≤1 ↔ k=9 ∧ d=0 := by
  unfold journey at *
  grind

end Talmud.LastDayNov
