import VerifiedTalmud.Catalog

namespace Talmud.GrazingDays
open Catalog
set_option autoImplicit false

def lost (p : Person) (days : Nat) :=
  p = «rav» ∧ 3 < days

theorem join (x y : Nat) :
    (¬lost «rav» x ∧ ¬lost «rav» y ∧ lost «rav» (x+y)) ↔
    x ≤ 3 ∧ y ≤ 3 ∧ 4-x ≤ y := by
  unfold lost at *
  grind

theorem first (d : Nat) : (¬lost «rav» d ∧ lost «rav» (d+1)) ↔ d=3 := by
  unfold lost at *
  grind

end Talmud.GrazingDays
