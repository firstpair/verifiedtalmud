import VerifiedTalmud.Catalog

namespace Talmud.LengthOfLabor
open Catalog

/- SOURCE: Niddah 38a:8–12.
MODELING: Meir’s example sums consecutive blocks, using the separate fifty-day and eighty-day components as variables. This verifies the exhibited length, not its maximality. -/

def length (p : Person) (early later : Nat) := if p=«rabbi-meir» then 2+7+2+early+later+7+2 else 0

theorem recover (x : Nat) : length «rabbi-meir» x 80=150 ↔ x=50 := by
  simp [length]; omega

theorem combined (x y : Nat) : length «rabbi-meir» x y=150 ↔ x+y=130 := by
  simp [length]; omega

end Talmud.LengthOfLabor
