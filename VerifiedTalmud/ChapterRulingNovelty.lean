import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 23b:9-10. Rav Sheshet tests the scope of Rav’s chapter-wide rule against a disputed case and an already settled one.
MODEL: Classify candidates by dispute and independent settlement. Count a general ruling as informative only if it applies and does not reproduce a known decision.
-/
namespace Talmud.ChapterRulingNovelty
open Catalog

def test (v w : Person) (d s : Prop) := v=«rav-sheshet» ∧ w=«rav» ∧ (¬d ∧ ¬s)

theorem criterion (d s : Prop) :
    (test «rav-sheshet» «rav» d False ∧ ¬test «rav-sheshet» «rav» d s) ↔ ¬d ∧ s := by
  simp [test,«rav-sheshet»,«rav»] at * <;> grind

theorem boundary (d s : Prop) :
    (¬test «rav-sheshet» «rav» d False ∧ ¬test «rav-sheshet» «rav» False s) ↔ d ∧ s := by
  simp [test,«rav-sheshet»,«rav»] at * <;> grind

end Talmud.ChapterRulingNovelty
