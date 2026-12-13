import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 28a:7-10. Abaye challenges Rav Yosef’s analogy between portion weighing on a festival and in a firstborn case.
MODEL: Test the two proposed limiting grounds separately, sacred disrespect and weekday appearance. These are alternative objections, not final rulings.
-/
namespace Talmud.WeighingParallelObjection
open Catalog

def test (v : Person) (respondent : Person) (festivalReason disrespect weekday : Prop) := v=«abaye» ∧ respondent=«rav-yosef-b-chiyya» ∧ (festivalReason ∧ ¬disrespect ∨ ¬festivalReason ∧ ¬weekday)

theorem criterion (d w : Prop) :
    test «abaye» «rav-yosef-b-chiyya» True d w ∧ ¬test «abaye» «rav-yosef-b-chiyya» False d w ↔ ¬d ∧ w := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (d w : Prop) :
    (test «abaye» «rav-yosef-b-chiyya» True d w ↔ test «abaye» «rav-yosef-b-chiyya» False d w) ↔ (d ↔ w) := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.WeighingParallelObjection
