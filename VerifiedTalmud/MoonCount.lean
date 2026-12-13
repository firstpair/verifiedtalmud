import VerifiedTalmud.Catalog

namespace Talmud.MoonCount
open Catalog
set_option autoImplicit false

/- A common offset means whether the walker must still be added.
   The quoted scale reaches its last category at three. -/
def distinctLevels (p : Person) (cap offset : Nat) :=
  p = «rav» ∧ min (2+offset) cap < min (3+offset) cap

theorem inferred (n : Nat) :
    distinctLevels «rav» 3 n ↔ n = 0 := by
  simp [distinctLevels]
  omega

theorem sensitivity (cap n : Nat) :
    distinctLevels «rav» cap n ↔ 2+n < cap := by
  simp [distinctLevels]
  omega

theorem changed_scale :
    distinctLevels «rav» 4 1 ∧ ¬distinctLevels «rav» 3 1 := by
  simp [inferred,sensitivity]

end Talmud.MoonCount
