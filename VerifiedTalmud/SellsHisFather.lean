import VerifiedTalmud.Catalog
/-! 99a:7–8. A mamzer. One sells his father for his mother’s ketuba. -/
namespace Talmud.SellsHisFather
open Catalog

def paragraph7 : List String := ["מאי", "קמ\"ל", "עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "ממזר"]
def paragraph8 : List String := ["ת\"ר", "יש", "מוכר", "את", "אביו", "להגבות", "אמו", "כתובתה", "כיצד", "ישראל", "לקח", "עבד", "ושפחה", "מן", "השוק", "ולהם", "בן", "ושחרר", "את", "השפחה", "ונשאה", "ועמד", "וכתב", "כל", "נכסיו", "לבנה", "נמצא", "זה", "מוכר", "את", "אביו", "להגבות", "לאמו", "כתובתה"]

def words : List String := paragraph7 ++ paragraph8
abbrev sells3559 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 9 = ["עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "ממזר"]) ∧
    (sells3559 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["יש", "מוכר", "את", "אביו", "להגבות", "אמו", "כתובתה"]) ∧
    (sells3559 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellsHisFather
