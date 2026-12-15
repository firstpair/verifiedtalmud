import VerifiedTalmud.Catalog
/-! 19a:5–6. The flags mark a bill of divorce and a document with a lien on property. When she comes to collect from buyers, we tell her to prove when the bill reached her. It may have been written in Nisan for a loan made only in Tishrei, and would then be used to seize property from buyers unlawfully. -/
namespace Talmud.LostBillOfDivorceReturned
open Catalog

def paragraph5 : List String := ["כי", "אתיא", "למטרף", "אמרינן", "לה", "אייתי", "ראיה", "אימת", "מטא", "גיטא", "לידך"]
def paragraph6 : List String := ["ומאי", "שנא", "משטרי", "חוב", "דתנן", "מצא", "שטרי", "חוב", "אם", "יש", "בהן", "אחריות", "נכסים", "לא", "יחזיר", "ואוקימנא", "כשחייב", "מודה", "ומשום", "שמא", "כתב", "ללוות", "בניסן", "ולא", "לוה", "עד", "תשרי", "וקא", "טריף", "לקוחות", "שלא", "כדין"]

def words : List String := paragraph5 ++ paragraph6
abbrev returned (isGet lien : Bool) : Bool := isGet || !lien

theorem textualCase (l : Bool) :
    ((words.drop 5).take 6 = ["אייתי", "ראיה", "אימת", "מטא", "גיטא", "לידך"]) ∧
    (returned true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    ((words.drop 19).take 7 = ["אם", "יש", "בהן", "אחריות", "נכסים", "לא", "יחזיר"]) ∧
    (returned false true = false ∧ returned false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostBillOfDivorceReturned
