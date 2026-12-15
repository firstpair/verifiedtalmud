import VerifiedTalmud.Catalog
/-! 24b:5–7. The first flag marks attendants of the upper level, the second an image made for worship. Only images of the attendants in the upper heaven are forbidden to make. For worship, even an image of a tiny worm is forbidden. -/
namespace Talmud.ImagesOfTheUpperAttendants
open Catalog

def paragraph5 : List String := ["ושאר", "שמשין", "מי", "שרי", "והא", "תניא", "לא", "תעשון", "אתי", "לא", "תעשון", "כדמות", "שמשיי", "המשמשין", "לפני", "במרום", "כגון", "אופנים", "ושרפים", "וחיות", "הקודש", "ומלאכי", "השרת", "אמר", "אביי", "לא", "אסרה", "תורה", "אלא", "שמשין", "שבמדור", "העליון"]
def paragraph6 : List String := ["ושבמדור", "התחתון", "מי", "שרי", "והתניא", "(שמות", "כ,", "ג)", "אשר", "בשמים", "לרבות", "חמה", "ולבנה", "כוכבים", "ומזלות", "ממעל", "לרבות", "מלאכי", "השרת", "כי", "תניא", "ההיא", "לעבדם"]
def paragraph7 : List String := ["אי", "לעבדם", "אפילו", "שלשול", "קטן", "נמי", "אין", "ה\"נ", "דתניא", "(שמות", "כ,", "ג)", "אשר", "בארץ", "לרבות", "הרים", "וגבעות", "ימים", "ונהרות", "אפיקים", "וגאיות", "מתחת", "לרבות", "שלשול", "קטן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev forbiddenImage (upperLevel forWorship : Bool) : Bool := upperLevel || forWorship

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 23).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 25).take 7 = ["לא", "אסרה", "תורה", "אלא", "שמשין", "שבמדור", "העליון"]) ∧
    (forbiddenImage true w = true ∧ forbiddenImage false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 76).take 4 = ["מתחת", "לרבות", "שלשול", "קטן"]) ∧
    (forbiddenImage false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImagesOfTheUpperAttendants
