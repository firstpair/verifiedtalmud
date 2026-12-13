import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 77b:10. Rav Yosef and Abaye exchange roles in two accounts of return permission after a lecture.
MODEL: Compare the argument common to the versions. Model future ability to attend for someone needing outward authorization and either return permission or an independent way home. This is a feasibility condition, not a forecast.
-/
namespace Talmud.ReturnCrossingIncentive
open Catalog

def test (v w : Person) (i r a : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«abaye» ∧ (i ∧ (r ∨ a))

theorem criterion (i a : Prop) :
    test «rav-yosef-b-chiyya» «abaye» i True a ∧ ¬test «rav-yosef-b-chiyya» «abaye» i False a ↔ i ∧ ¬a := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (i r : Prop) :
    (test «rav-yosef-b-chiyya» «abaye» i r True ∧ test «rav-yosef-b-chiyya» «abaye» i r False) ↔ i ∧ r := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.ReturnCrossingIncentive
