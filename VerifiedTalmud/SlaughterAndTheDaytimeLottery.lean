import VerifiedTalmud.Catalog
/-! 27b:8. For this objection compare the proposed daytime liability rule with one also covering the opening service. Slaughter is the stated example outside the liability test. Use the special answer about slaughter and the subsequent call to check its time. This local comparison does not classify every night service. -/
namespace Talmud.SlaughterAndTheDaytimeLottery
open Catalog

def words : List String := ["למימרא", "דעבודת", "יום", "ושזר", "חייב", "עליה", "מיתה", "בעיא", "פייס", "אין", "זר", "חייב", "עליה", "מיתה", "לא", "בעיא", "פייס", "והרי", "שחיטה", "שאני", "שחיטה", "דתחלת", "עבודה", "היא"]
def context27bp7 : List String := ["למימרא", "דעבודת", "יום", "בעיא", "פייס", "עבודת", "לילה", "לא", "בעיא", "פייס", "והרי", "אברים", "ופדרים", "סוף", "עבודה", "דיממא", "היא", "והרי", "תרומת", "הדשן", "משום", "מעשה", "שהיה"]
def context27bp9 : List String := ["אמר", "מר", "זוטרא", "ואיתימא", "רב", "אשי", "והא", "אנן", "לא", "תנן", "הכי", "אמר", "להם", "הממונה", "צאו", "וראו", "אם", "הגיע", "זמן", "השחיטה", "ואילו", "זמן", "שני", "גזירי", "עצים", "לא", "קתני"]


def draw (day liable initiates : Bool) := day && (liable || initiates)

theorem counterexample (d l start : Bool) :
    ((context27bp7.drop 0).take 5 = ["למימרא", "דעבודת", "יום", "בעיא", "פייס"] ∧
     (words.drop 9).take 10 = ["אין", "זר", "חייב", "עליה", "מיתה", "לא", "בעיא", "פייס", "והרי", "שחיטה"]) ∧
    (draw d l start ≠ (d && l) ↔ d = true ∧ l = false ∧ start = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> cases start <;> decide

theorem scopeOfException (d l : Bool) :
    ((context27bp9.drop 14).take 6 = ["צאו", "וראו", "אם", "הגיע", "זמן", "השחיטה"] ∧
     (words.drop 19).take 5 = ["שאני", "שחיטה", "דתחלת", "עבודה", "היא"]) ∧
    (draw d l true ≠ draw d l false ↔ d = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.SlaughterAndTheDaytimeLottery
