import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 72b:5. Rabbi Meir’s report is compared with the dispute Rabbi Shimon assigns to Rabbi Eliezer and Rabbi Yehoshua.
MODEL: For the mistaken Paschal designation on Sabbath, track exemption and fitness of the substitute. Exclude the separate communal case.
-/
namespace Talmud.PaschalSuitabilityReports
open Catalog

def test (v : Person) (f : Prop) := v=«rabbi-meir» ∨ v=«rabbi-yehoshua-b-hananyah» ∧ f

theorem criterion (f : Prop) :
    (test «rabbi-yehoshua-b-hananyah» f ↔ test «rabbi-meir» f) ↔ ¬(test «rabbi-yehoshua-b-hananyah» f ↔ test «rabbi-eliezer-b-hyrcanus» f) := by
  simp [test,«rabbi-meir»,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (f : Prop) :
    test «rabbi-meir» f ∧ ¬test «rabbi-yehoshua-b-hananyah» f ∧ ¬test «rabbi-eliezer-b-hyrcanus» f ↔ ¬f := by
  simp [test,«rabbi-meir»,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.PaschalSuitabilityReports
