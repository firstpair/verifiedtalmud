import VerifiedTalmud.Catalog
/-! 5b:2–3. The flag says whether doubtful. Marked. -/
namespace Talmud.MarkingGraves
open Catalog

def paragraph2 : List String := ["תנו", "רבנן", "אין", "מציינין", "לא", "על", "כזית", "מן", "המת", "ולא", "על", "עצם", "כשעורה", "ולא", "על", "דבר", "שאינו", "מטמא", "באהל", "אבל", "מציינין", "על", "השדרה", "ועל", "הגולגולת", "על", "רוב", "בנין", "ועל", "רוב", "מנין", "המת"]
def paragraph3 : List String := ["ואין", "מציינין", "על", "הוודאות", "אבל", "מציינין", "על", "הספיקות", "ואלו", "הן", "הספיקות", "סככות", "ופרעות", "ובית", "הפרס", "ואין", "מעמידין", "ציון", "במקום", "טומאה", "שלא", "להפסיד", "את", "הטהרות", "ואין", "מרחיקין", "ציון", "ממקום", "טומאה", "שלא", "להפסיד", "את", "ארץ", "ישראל"]

def words : List String := paragraph2 ++ paragraph3
abbrev mark4292 (doubtful : Bool) : Bool := doubtful

theorem textualCase  :
    ((words.drop 32).take 4 = ["ואין", "מציינין", "על", "הוודאות"]) ∧
    (mark4292 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 4 = ["אבל", "מציינין", "על", "הספיקות"]) ∧
    (mark4292 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarkingGraves
