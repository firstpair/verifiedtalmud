import VerifiedTalmud.Catalog
/-! 140a:19. Model only the passage’s proposed continuation exception. The danger parameter concerns interruption of an existing course. Treat the Thursday and Friday history and the stated danger as assumptions of the argument, without drawing a medical conclusion. -/
namespace Talmud.ContinuingTheCourseInTheShabbatObjection
open Catalog

def words : List String := ["כמאן", "דשרי", "אפילו", "למאן", "דאסר", "ה\"מ", "היכא", "דלא", "אישתי", "כלל", "אבל", "הכא", "כיון", "דאישתי", "חמשא", "ומעלי", "שבתא", "אי", "לא", "שתי", "בשבת", "מיסתכן"]

abbrev allowed (lenient continuing danger : Bool) := lenient || (continuing && danger)

theorem textualCase (d : Bool) :
    ((words.drop 2).take 3 = ["אפילו", "למאן", "דאסר"] ∧
     (words.drop 6).take 4 = ["היכא", "דלא", "אישתי", "כלל"]) ∧
    (allowed false false d = false ∧ allowed true false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c d : Bool) :
    ((words.drop 12).take 10 = ["כיון", "דאישתי", "חמשא", "ומעלי", "שבתא", "אי", "לא", "שתי", "בשבת", "מיסתכן"]) ∧
    (allowed true c d = allowed false c d ↔ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.ContinuingTheCourseInTheShabbatObjection
