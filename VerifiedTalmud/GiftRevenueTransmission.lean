import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 9:1:5. Rav Yehuda reports Rav’s restriction on selling the produce of a field given by the husband.
MODEL: Test Rabbi Ammi’s proposed inference from a third-party gift. Track whether the revenue premise holds, whether the husband transferred by sale instead, and whether he has revenue rights. The sale is excluded from this inference and its outcome left open.
-/
namespace Talmud.GiftRevenueTransmission
open Catalog

def test (v w : Person) (a s r : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ ((a ∧ ¬s → r))

theorem criterion (a s : Prop) :
    test «rav-yehudah-b-yechezkel» «rav» a s True ∧ ¬test «rav-yehudah-b-yechezkel» «rav» a s False ↔ a ∧ ¬s := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (a r : Prop) :
    test «rav-yehudah-b-yechezkel» «rav» a True r ∧ ¬test «rav-yehudah-b-yechezkel» «rav» a False r ↔ a ∧ ¬r := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.GiftRevenueTransmission
