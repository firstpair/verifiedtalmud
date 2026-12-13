import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 14a:7. Rabbi Meir permits immediate use after the future designation of two, ten and nine log. Rabbi Yehuda objects.
MODEL: Apply the given amounts to separate hundred-log barrels. Compare how much can be used immediately under this arrangement alone.
-/
namespace Talmud.WineReservation
open Catalog

def test (v : Person) (barrels : Nat) := if v=«rabbi-meir» then 100*barrels-(2*barrels+10*barrels+9*barrels) else 0

theorem balance (n : Nat) :
    test «rabbi-meir» n+21*n=100*n ∧ (test «rabbi-meir» n>test «rabbi-yehudah-b-ilai» n ↔ n>0) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> omega

theorem minimum (n need : Nat) :
    need≤test «rabbi-meir» n ↔ (need+78)/79≤n := by
  simp [test,«rabbi-meir»] at * <;> omega

end Talmud.WineReservation
