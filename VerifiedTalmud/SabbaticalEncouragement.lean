import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 62a:11. Rav’s restriction on hoeing and repeated greetings is reconciled with Rav Yehuda’s verbal encouragement.
MODEL: Consider a candidate act described by words of encouragement, physical labor and a doubled greeting. Test the reconciliation only.
-/
namespace Talmud.SabbaticalEncouragement
open Catalog

def test (v w : Person) (e h d : Prop) := v=«rav» ∧ w=«rav-yehudah-b-yechezkel» ∧ (e ∧ ¬h ∧ ¬d)

theorem criterion (e h d : Prop) :
    test «rav» «rav-yehudah-b-yechezkel» e False d ∧ ¬test «rav» «rav-yehudah-b-yechezkel» e h d ↔ e ∧ h ∧ ¬d := by
  simp [test,«rav»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (e h d : Prop) :
    ¬test «rav» «rav-yehudah-b-yechezkel» e False d ∧ ¬test «rav» «rav-yehudah-b-yechezkel» e h False ∧ test «rav» «rav-yehudah-b-yechezkel» e False False ↔ e ∧ h ∧ d := by
  simp [test,«rav»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.SabbaticalEncouragement
