import VerifiedTalmud.Catalog
/-! 123a:16–17. The first flag marks a needle, the second that it is perforated. The baraita permits both kinds. The first flag marks a finished needle, the second that its eye and point are intact. Unfinished blanks may still be put to use; a finished needle that lost its eye or point is thrown among the scrap. -/
namespace Talmud.NeedleBlanksOnShabbat
open Catalog

def paragraph16 : List String := ["מיתיבי", "מחט", "בין", "נקובה", "בין", "שאינה", "נקובה", "מותר", "לטלטלה", "בשבת", "ולא", "אמרו", "נקובה", "אלא", "לענין", "טומאה", "בלבד"]
def paragraph17 : List String := ["תרגמא", "אביי", "אליבא", "דרבא", "בגולמי", "עסקינן", "זימנין", "דמימלך", "עלייהו", "ומשוי", "להו", "מנא", "אבל", "היכא", "דניטל", "חררה", "או", "עוקצה", "אדם", "זורקה", "לבין", "גרוטאות"]

def words : List String := paragraph16 ++ paragraph17
abbrev baraitaMovable (isNeedle perforated : Bool) := isNeedle
abbrev movable (finished intact : Bool) := !finished || intact

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 17).take 2 = ["תרגמא", "אביי"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["אליבא", "דרבא"]) else
  false

theorem textualCase (n p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["בין", "נקובה", "בין", "שאינה", "נקובה", "מותר", "לטלטלה", "בשבת"]) ∧
    (baraitaMovable n p = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases p <;> decide

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 4 = ["אדם", "זורקה", "לבין", "גרוטאות"]) ∧
    ((movable true i = true ↔ i = true) ∧ movable false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.NeedleBlanksOnShabbat
