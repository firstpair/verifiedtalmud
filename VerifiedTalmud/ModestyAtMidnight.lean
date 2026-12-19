import VerifiedTalmud.Catalog
/-! 20b:1–2. Midnight. Not to think of another. -/
namespace Talmud.ModestyAtMidnight
open Catalog

def paragraph1 : List String := ["בניך", "יפיפין", "ביותר", "אמרה", "להן", "אינו", "מספר", "עמי", "לא", "בתחלת", "הלילה", "ולא", "בסוף", "הלילה", "אלא", "בחצות", "הלילה", "וכשהוא", "מספר", "מגלה", "טפח", "ומכסה", "טפח", "ודומה", "עליו", "כמי", "שכפאו", "שד"]
def paragraph2 : List String := ["ואמרתי", "לו", "מה", "טעם", "ואמר", "לי", "כדי", "שלא", "אתן", "את", "עיני", "באשה", "אחרת", "ונמצאו", "בניו", "באין", "לידי", "ממזרות"]

def words : List String := paragraph1 ++ paragraph2
abbrev mamzerut4814 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 9 = ["לא", "בתחלת", "הלילה", "ולא", "בסוף", "הלילה", "אלא", "בחצות", "הלילה"]) ∧
    (mamzerut4814 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 7 = ["כדי", "שלא", "אתן", "את", "עיני", "באשה", "אחרת"]) ∧
    (mamzerut4814 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ModestyAtMidnight
