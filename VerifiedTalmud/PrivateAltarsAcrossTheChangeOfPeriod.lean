import VerifiedTalmud.Catalog
/-! 106b:1–5. Fix an outside offering during the prohibited period. The pair records the prohibition and exposure to karet in this baraita. Changing dedication time leaves the prohibition intact. Consider one transition from permission to prohibition. Earlier dedication leaves the duty to bring the offering inside and the bar on outside sacrifice, while the limiting word excludes karet. -/
namespace Talmud.PrivateAltarsAcrossTheChangeOfPeriod
open Catalog

def paragraph1 : List String := ["שהרי", "עונשן", "אמור", "(ויקרא", "יז,", "ד)", "ואל", "פתח", "אהל", "מועד", "אזהרה", "דכתיב", "(דברים", "יב,", "יג)", "השמר", "לך", "פן", "תעלה", "עולותיך"]
def paragraph2 : List String := ["מכאן", "ואילך", "בזבחים", "שהקדישן", "בשעת", "היתר", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"]
def paragraph3 : List String := ["שנא'", "(ויקרא", "יז,", "ה)", "למען", "אשר", "יביאו", "בני", "ישראל", "את", "זבחיהם", "אשר", "הם", "זובחים", "זבחים", "שהתרתי", "לך", "כבר", "על", "פני", "השדה", "לומר", "לך", "הזובח", "בשעת", "איסור", "הבמות", "מעלה", "עליו", "הכתוב", "כאילו", "הקריב", "על", "פני", "השדה"]
def paragraph4 : List String := ["(ויקרא", "יז,", "ה)", "והביאום", "לה'", "זו", "מצות", "עשה", "לא", "תעשה", "מניין", "ת\"ל", "(ויקרא", "יז,", "ז)", "ולא", "יזבחו", "עוד"]
def paragraph5 : List String := ["יכול", "יהא", "ענוש", "כרת", "ת\"ל", "(ויקרא", "יז,", "ז)", "חוקת", "עולם", "תהיה", "זאת", "להם", "לדורותם", "זאת", "להם", "ולא", "אחרת", "להם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev outside1417 (dedicatedBefore offeredAfter : Bool) := (offeredAfter, offeredAfter && !dedicatedBefore)

theorem textualCase (d : Bool) :
    ((words.drop 0).take 3 = ["שהרי", "עונשן", "אמור"] ∧
     (words.drop 15).take 5 = ["השמר", "לך", "פן", "תעלה", "עולותיך"] ∧
     (words.drop 23).take 8 = ["שהקדישן", "בשעת", "היתר", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"] ∧
     (words.drop 45).take 4 = ["זבחים", "שהתרתי", "לך", "כבר"]) ∧
    ((outside1417 d true).1 = true ∧ ((outside1417 d true).2 = true ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d o : Bool) :
    ((words.drop 69).take 5 = ["והביאום", "לה'", "זו", "מצות", "עשה"] ∧
     (words.drop 81).take 3 = ["ולא", "יזבחו", "עוד"] ∧
     (words.drop 98).take 5 = ["זאת", "להם", "ולא", "אחרת", "להם"]) ∧
    (outside1417 d o = (true,false) ↔ d = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

end Talmud.PrivateAltarsAcrossTheChangeOfPeriod
