import VerifiedTalmud.Catalog

namespace Talmud.PrivatePath
open Catalog
set_option autoImplicit false

def fits (p : Person) (width : Nat) :=
  8 ≤ width ∨ (p = «rav-huna» ∧ 5 ≤ width)

theorem gap (w : Nat) :
    fits «rav-huna» w ∧ w < 8 ↔ w=5 ∨ w=6 ∨ w=7 := by
  unfold fits at *
  grind

theorem sharing (w : Nat) :
    (fits «rav-huna» w ∧ ¬fits «rav-huna» (w/2)) ↔ 5 ≤ w ∧ w < 10 := by
  unfold fits at *
  grind

end Talmud.PrivatePath
