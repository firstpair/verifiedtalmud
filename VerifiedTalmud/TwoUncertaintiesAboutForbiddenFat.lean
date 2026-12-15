import VerifiedTalmud.Catalog
/-! 17a:26. Hold the hypothetical portion size fixed and compare eating with abstention. Compare two possible measures with the fact of consumption held fixed. The fragment raises the cases without deciding liability. -/
namespace Talmud.TwoUncertaintiesAboutForbiddenFat
open Catalog

def words : List String := ["מתני׳", "ספק", "אכל", "חלב", "ספק", "לא", "אכל", "ואפילו", "אכל", "ספק", "יש", "בו", "כשיעור", "וספק"]

abbrev complete58 (ate enough : Bool) := ate && enough

theorem textualCase (q : Bool) :
    ((words.drop 1).take 6 = ["ספק", "אכל", "חלב", "ספק", "לא", "אכל"]) ∧
    (complete58 true q ≠ complete58 false q ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (a : Bool) :
    ((words.drop 7).take 7 = ["ואפילו", "אכל", "ספק", "יש", "בו", "כשיעור", "וספק"]) ∧
    (complete58 a true ≠ complete58 a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoUncertaintiesAboutForbiddenFat
