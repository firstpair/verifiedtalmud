import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 32b:7. Compare 32b:8–9. The two units of Psalm 24 count as two and three or one and two. Psalm 47 contributes two and one or one and one.
MODEL: Add the four stated counts and an arbitrary number of undisputed additional citations.
-/
namespace Talmud.KingshipArithmetic
open Catalog

def total (v : Person) (other : Nat) :=
  if v = «rabbi-yose-b-chalafta» then other + (2+3) + (2+1)
  else if v = «rabbi-yehudah-b-ilai» then other + (1+2) + (1+1)
  else other

theorem difference (n : Nat) :
    total «rabbi-yose-b-chalafta» n = total «rabbi-yehudah-b-ilai» n + 3 := by
  simp [total, «rabbi-yose-b-chalafta», «rabbi-yehudah-b-ilai»]

theorem enough (n : Nat) :
    (10 ≤ total «rabbi-yose-b-chalafta» n ∧ total «rabbi-yehudah-b-ilai» n < 10) ↔
    2 ≤ n ∧ n ≤ 4 := by
  simp [total, «rabbi-yose-b-chalafta», «rabbi-yehudah-b-ilai»]
  omega

theorem commonShortfall (n : Nat) :
    10 - total «rabbi-yehudah-b-ilai» n = 10 - total «rabbi-yose-b-chalafta» n ↔
    5 ≤ n := by
  simp [total, «rabbi-yose-b-chalafta», «rabbi-yehudah-b-ilai»]
  omega

end Talmud.KingshipArithmetic
