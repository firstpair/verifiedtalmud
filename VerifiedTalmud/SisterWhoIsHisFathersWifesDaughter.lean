import VerifiedTalmud.Catalog
/-! 22b:10–12. The first flag selects Rabbi Yosei son of Rabbi Yehuda; the second marks a sister who is also the daughter of his father’s wife. He is liable only for his sister. -/
namespace Talmud.SisterWhoIsHisFathersWifesDaughter
open Catalog

def paragraph10 : List String := ["תנו", "רבנן", "הבא", "על", "אחותו", "והיא", "בת", "אשת", "אביו", "חייב", "משום", "אחותו", "ומשום", "בת", "אשת", "אביו", "רבי", "יוסי", "בן", "יהודה", "אומר", "אינו", "חייב", "אלא", "משום", "אחותו", "בלבד", "ולא", "מפני", "בת", "אשת", "אביו"]
def paragraph11 : List String := ["מאי", "טעמייהו", "דרבנן", "אמרי", "מכדי", "כתיב", "(ויקרא", "יח,", "ט)", "ערות", "אחותך", "בת", "אביך", "או", "בת", "אמך", "ערות", "בת", "אשת", "אביך", "מולדת", "אביך", "אחותך", "היא", "למה", "לי", "ש\"מ", "לחייבו", "משום", "אחותו", "ומשום", "בת", "אשת", "אביו"]
def paragraph12 : List String := ["ורבי", "יוסי", "בר'", "יהודה", "אמר", "קרא", "אחותך", "היא", "משום", "אחותו", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "בת", "אשת", "אביו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev sinOfferings (yoseView alsoFathersWifesDaughter : Bool) : Nat := if alsoFathersWifesDaughter && !yoseView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 17).take 1 = ["יוסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 9).take 7 = ["חייב", "משום", "אחותו", "ומשום", "בת", "אשת", "אביו"]) ∧
    (sinOfferings false d = 2 ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 74).take 11 = ["משום", "אחותו", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "בת", "אשת", "אביו"]) ∧
    (sinOfferings true d = 1) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SisterWhoIsHisFathersWifesDaughter
