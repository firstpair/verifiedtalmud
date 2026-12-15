import VerifiedTalmud.Catalog
/-! 36a:3–4. Compare the words introducing the first and second readings of the verse. Represent sin as the stated impediment in the second arrival. Treat the account as the premises of this argument. -/
namespace Talmud.TheTwoPassagesAndTheSecondArrival
open Catalog

def paragraph3 : List String := ["ואומר", "(שמות", "טו,", "טז)", "תפול", "עליהם", "אימתה", "ופחד", "עד", "יעבר", "עמך", "ה'", "זו", "ביאה", "ראשונה", "עד", "יעבר", "עם", "זו", "קנית", "זו", "ביאה", "שניה"]
def paragraph4 : List String := ["אמור", "מעתה", "ראויין", "היו", "ישראל", "לעשות", "להם", "נס", "בביאה", "שניה", "כביאה", "ראשונה", "אלא", "שגרם", "החטא"]

def words : List String := paragraph3 ++ paragraph4
abbrev outcome (worthy prevented : Bool) := worthy && !prevented

theorem textualCase  :
    ((words.drop 8).take 7 = ["עד", "יעבר", "עמך", "ה'", "זו", "ביאה", "ראשונה"] ∧
     (words.drop 15).take 8 = ["עד", "יעבר", "עם", "זו", "קנית", "זו", "ביאה", "שניה"]) ∧
    ((paragraph3.drop 8).take 2 = ["עד","יעבר"] ∧ (paragraph3.drop 15).take 2 = ["עד","יעבר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 25).take 13 = ["ראויין", "היו", "ישראל", "לעשות", "להם", "נס", "בביאה", "שניה", "כביאה", "ראשונה", "אלא", "שגרם", "החטא"]) ∧
    (outcome true false ≠ outcome true p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheTwoPassagesAndTheSecondArrival
