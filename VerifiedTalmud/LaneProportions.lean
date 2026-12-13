import VerifiedTalmud.Catalog

namespace Talmud.LaneProportions
open Catalog
set_option autoImplicit false

def alley (p : Person) (openings : Prop) (length width : Nat) :=
  p = «rav-nachman-b-yaakov» ∧ openings ∧ width < length

theorem roles (o : Prop) (l w : Nat) :
    (alley «rav-nachman-b-yaakov» o l w ∨ alley «rav-nachman-b-yaakov» o w l) ↔
    o ∧ l ≠ w := by
  unfold alley at *
  grind

theorem repair (l w n : Nat) (short : l ≤ w) :
    alley «rav-nachman-b-yaakov» True (l+n) w ↔ w-l < n := by
  unfold alley at *
  grind

end Talmud.LaneProportions
