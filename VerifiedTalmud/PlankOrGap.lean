import VerifiedTalmud.Catalog

namespace Talmud.PlankOrGap
open Catalog
set_option autoImplicit false

def optionOne (plank gap : Nat) := gap < 4 ∨ 4 ≤ plank
def optionTwo (gap : Nat) := 4 ≤ gap

theorem choice (w g : Nat) : optionOne w g ∧ optionTwo g ↔ 4 ≤ w ∧ 4 ≤ g := by
  unfold optionOne optionTwo at *
  grind

theorem forced (w g : Nat) : (optionOne w g ↔ ¬optionTwo g) ↔ g < 4 ∨ w < 4 := by
  unfold optionOne optionTwo at *
  grind

end Talmud.PlankOrGap
