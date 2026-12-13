import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 12b:5-7. Rabbi Yehuda and Rabbi Nehemiah divide over arm and maidservant. The replies posit an extended arm or a remaining attendant.
MODEL: Leave the assignments open. Test which textual explanations can survive given each reply.
-/
namespace Talmud.ArmAndAttendant
open Catalog

def test (v : Person) (firstArm extended attendant : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (firstArm ∧ extended ∨ ¬firstArm ∧ attendant) ∨ v=«rabbi-nehemiyah» ∧ (firstArm ∧ attendant ∨ ¬firstArm ∧ extended)

theorem criterion (f e a : Prop) :
    test «rabbi-yehudah-b-ilai» f e a ∧ test «rabbi-nehemiyah» f e a ↔ e ∧ a := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> grind

theorem boundary (f e a : Prop) :
    (test «rabbi-yehudah-b-ilai» f e a ↔ test «rabbi-nehemiyah» f e a) ↔ (e ↔ a) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> grind

end Talmud.ArmAndAttendant
