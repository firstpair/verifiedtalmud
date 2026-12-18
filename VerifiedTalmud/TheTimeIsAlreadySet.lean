import VerifiedTalmud.Catalog
/-! 96b:13–14. The flag says whether the time of punishment was already fixed. The time is already set, so he should come. -/
namespace Talmud.TheTimeIsAlreadySet
open Catalog

def paragraph13 : List String := ["שלח", "להו", "הדרי", "רשיעי", "בתשובה", "ובעו", "רחמי", "ומייתו", "ליה", "שלחו", "ליה", "כבר", "קבע", "להן", "זמן", "שנאמר", "(משלי", "ז,", "כ)", "ליום", "הכסא", "יבא", "(לביתו", "אין", "כסא", "אלא", "זמן", "שנאמר", "(תהלים", "פא,", "ד)", "בכסה", "ליום", "חגנו", "שלח", "להו", "סיתווא", "הוא", "ולא", "מצינא", "דאתי", "מתלגא", "וממיטרא"]
def paragraph14 : List String := ["שלחו", "ליה", "תא", "אשינא", "דטורא", "שנאמר", "(ישעיהו", "טז,", "א)", "שלחו", "כר", "מושל", "ארץ", "מסלע", "מדברה", "אל", "הר", "בת", "ציון", "שלח", "להו", "אי", "אתינא", "לית", "לי", "דוכתא", "דיתיבנא", "ביה", "שלחו", "ליה", "קברות", "שלהם", "מעולין", "מפלטירין", "שלך", "דכתיב", "(ירמיהו", "ח,", "א)", "בעת", "ההיא", "נאום", "ה'", "יוציאו", "את", "עצמות", "מלכי", "יהודה", "ואת", "עצמות", "שריו", "ואת", "עצמות", "הכהנים", "ואת", "עצמות", "הנביאים", "ואת", "עצמות", "יושבי", "ירושלים", "מקבריהם", "ושטחום", "לשמש", "ולירח", "ולכל", "צבא", "השמים", "אשר", "אהבום", "ואשר", "עבדום", "ואשר", "הלכו", "אחריהם"]

def words : List String := paragraph13 ++ paragraph14
abbrev come2475 (timeSet : Bool) : Bool := timeSet

theorem textualCase  :
    ((words.drop 2).take 5 = ["הדרי", "רשיעי", "בתשובה", "ובעו", "רחמי"]) ∧
    (come2475 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["כבר", "קבע", "להן", "זמן"]) ∧
    (come2475 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTimeIsAlreadySet
