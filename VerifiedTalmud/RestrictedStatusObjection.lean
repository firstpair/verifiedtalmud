import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 45a:2-3. Rabbi Shimon ben Yehuda gives a necessary condition for the disputed lineage status. Rav Yosef restricts the earlier agreement to Rabbi rather than including every authority.
MODEL: Test a hypothetical universal affirmative claim against the necessary condition, then test a restricted report that commits only Rabbi. The legal classification itself is not decided.
-/
namespace Talmud.RestrictedStatusObjection
open Catalog

def test (v : Person) (forbidden karet attributed : Prop) := v=«rabbi-shimon-b-yehudah» ∧ (attributed → forbidden ∧ karet) ∨ v=«rav-yosef-b-chiyya» ∧ ¬attributed

theorem criterion (f k : Prop) :
    ¬test «rabbi-shimon-b-yehudah» f k True ∧ test «rabbi-shimon-b-yehudah» f k False ↔ ¬f ∨ ¬k := by
  simp [test,«rabbi-shimon-b-yehudah»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (f k : Prop) :
    (∃ a : Prop, test «rabbi-shimon-b-yehudah» f k a ∧ test «rav-yosef-b-chiyya» f k a) ∧ (¬test «rabbi-shimon-b-yehudah» f k True ↔ ¬f ∨ ¬k) := by
  constructor
  · exact ⟨False,by simp [test,«rabbi-shimon-b-yehudah»,«rav-yosef-b-chiyya»]⟩
  · simp [test,«rabbi-shimon-b-yehudah»,«rav-yosef-b-chiyya»] <;> grind

end Talmud.RestrictedStatusObjection
