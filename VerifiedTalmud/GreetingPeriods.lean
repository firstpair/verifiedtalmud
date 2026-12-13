import VerifiedTalmud.Catalog

namespace Talmud.GreetingPeriods
open Catalog
set_option autoImplicit false

def greeting (d : Nat) (r i : Prop) := ((r ↔ 3<d) ∧ (i ↔ 7<d))

theorem middle (d : Nat) : greeting d True False ↔ 4≤d ∧ d≤7 := by
  unfold greeting at *
  grind

theorem order (d : Nat) (r i : Prop) (x : greeting d r i) : (i → r) ∧ ¬ greeting d False True := by
  unfold greeting at *
  grind

end Talmud.GreetingPeriods
