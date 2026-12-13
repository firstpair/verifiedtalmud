import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 14b:7. Rav Yehuda in Rav’s name and Rav Nahman differ about permission to sleep today for a backward condition.
MODEL: Test the precaution concerning today only. For Rav Yehuda include his explicit concession on the reversed formula. For comparison treat tomorrow’s sleep as a possible activating event.
-/
namespace Talmud.SleepVowDirection
open Catalog

def test (v : Person) (b t : Prop) := (v=«rav-yehudah-b-yechezkel» ∧ ¬(b ∧ t)) ∨ v=«rav-nachman-b-yaakov»

theorem criterion (b t : Prop) :
    test «rav-nachman-b-yaakov» b t ∧ ¬test «rav-yehudah-b-yechezkel» b t ↔ b ∧ t := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (b t : Prop) :
    (test «rav-yehudah-b-yechezkel» b t ↔ test «rav-yehudah-b-yechezkel» (¬b) t) ↔ ¬t := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.SleepVowDirection
