import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 19b:12-14. Yosef proposes another person’s assistance. Abaye identifies the disagreement as whether supported standing counts.
MODEL: Use the same assistance scenario for both accounts. Test physical feasibility and recognition of assisted standing as separate requirements.
-/
namespace Talmud.SupportedStanding
open Catalog

def test (v : Person) (interpreter : Person) (independent assisted recognized : Prop) := v=«rav-yosef-b-chiyya» ∧ interpreter=«abaye» ∧ (independent ∨ assisted ∧ recognized)

theorem criterion (i a : Prop) :
    test «rav-yosef-b-chiyya» «abaye» i a True ∧ ¬test «rav-yosef-b-chiyya» «abaye» i a False ↔ a ∧ ¬i := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (i r : Prop) :
    test «rav-yosef-b-chiyya» «abaye» i True r ∧ ¬test «rav-yosef-b-chiyya» «abaye» i False r ↔ ¬i ∧ r := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.SupportedStanding
