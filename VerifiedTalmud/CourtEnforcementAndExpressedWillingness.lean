import VerifiedTalmud.Catalog
/-! 6a:5–7. Compare voluntary and court-directed cases solely on the requirement of expressed willingness. Use the stated declaration as the endpoint. The model draws no conclusion about private intention. -/
namespace Talmud.CourtEnforcementAndExpressedWillingness
open Catalog

def paragraph5 : List String := ["ת\"ר", "(דברים", "כג,", "כד)", "מוצא", "שפתיך", "זו", "מצות", "עשה", "תשמור", "זו", "מצות", "לא", "תעשה", "ועשית", "אזהרה", "לב\"ד", "שיעשוך", "כאשר", "נדרת", "זה", "נדר", "לה'", "אלהיך", "אלו", "חטאות", "ואשמות", "עולות", "ושלמים", "נדבה", "כמשמעו", "אשר", "דברת", "אלו", "קדשי", "בדק", "הבית", "בפיך", "זו", "צדקה"]
def paragraph6 : List String := ["אמר", "מר", "מוצא", "שפתיך", "זו", "מצות", "עשה", "למה", "לי", "(דברים", "יב,", "ה)", "מובאת", "שמה", "והבאתם", "שמה", "נפקא", "תשמור", "זו", "מצות", "לא", "תעשה", "למה", "לי", "מלא", "תאחר", "לשלמו", "נפקא"]
def paragraph7 : List String := ["ועשית", "אזהרה", "לב\"ד", "שיעשוך", "למה", "לי", "מיקריב", "אותו", "נפקא", "דתניא", "(ויקרא", "א,", "ג)", "יקריב", "אותו", "מלמד", "שכופין", "אותו", "יכול", "בעל", "כרחו", "ת\"ל", "(ויקרא", "א,", "ג)", "לרצונו", "הא", "כיצד", "כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev sufficient (directed willing : Bool) := (!directed && willing) || (directed && willing)

theorem textualCase (d : Bool) :
    ((words.drop 14).take 4 = ["ועשית", "אזהרה", "לב\"ד", "שיעשוך"] ∧
     (words.drop 81).take 5 = ["יקריב", "אותו", "מלמד", "שכופין", "אותו"] ∧
     (words.drop 86).take 3 = ["יכול", "בעל", "כרחו"]) ∧
    (sufficient d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w : Bool) :
    ((words.drop 93).take 9 = ["לרצונו", "הא", "כיצד", "כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]) ∧
    (sufficient true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CourtEnforcementAndExpressedWillingness
