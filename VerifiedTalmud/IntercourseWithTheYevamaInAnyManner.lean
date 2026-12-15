import VerifiedTalmud.Catalog
/-! 53b:8–9. Manners 0 to 3 are unwitting, intentional, coerced and willing. He acquires her in all four. The first flag says she is one of the forbidden or unfit women, the second that there was intercourse. Then he disqualified her, whatever the manner. -/
namespace Talmud.IntercourseWithTheYevamaInAnyManner
open Catalog

def paragraph8 : List String := ["מתני׳", "הבא", "על", "יבמתו", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון", "אפי'", "הוא", "שוגג", "והיא", "מזידה", "הוא", "מזיד", "והיא", "שוגגת", "הוא", "אנוס", "והיא", "לא", "אנוסה", "היא", "אנוסה", "והוא", "לא", "אנוס", "אחד", "המערה", "ואחד", "הגומר", "קנה", "ולא", "חילק", "בין", "ביאה", "לביאה"]
def paragraph9 : List String := ["וכן", "הבא", "על", "אחת", "מכל", "העריות", "שבתורה", "או", "פסולות", "כגון", "אלמנה", "לכ\"ג", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לממזר", "ולנתין", "פסלה", "ולא", "חילק", "בין", "ביאה", "לביאה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev acquires (manner : Nat) : Bool := manner < 4
abbrev disqualifies (forbidden intercourse : Bool) : Bool := forbidden && intercourse

theorem textualCase  :
    ((words.drop 4).take 8 = ["בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון"]) ∧
    (((List.range 4).filter acquires).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 64).take 5 = ["פסלה", "ולא", "חילק", "בין", "ביאה"]) ∧
    (disqualifies true i = i ∧ disqualifies false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IntercourseWithTheYevamaInAnyManner
