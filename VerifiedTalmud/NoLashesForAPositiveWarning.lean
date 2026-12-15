import VerifiedTalmud.Catalog
/-! 4a:1–2. The first flag says the act has a negative commandment, the second that it has only a positive one. “You shall not curse the deaf” is a negative commandment, so cursing is punishable. It is a warning in the form of a positive command, and lashes are not given for that. -/
namespace Talmud.NoLashesForAPositiveWarning
open Catalog

def paragraph1 : List String := ["לא", "מצית", "אמרת", "דכתיב", "(ויקרא", "יט,", "יד)", "לא", "תקלל", "חרש", "ואי", "אמרת", "בשלמא", "לקלל", "את", "חבירו", "אזהרתיה", "מהכא", "דכתיב", "לא", "תקלל", "חרש", "אלא", "אי", "אמרת", "מוציא", "ש\"ש", "לבטלה", "אזהרתיה", "מהיכא"]
def paragraph2 : List String := ["אלמה", "לא", "והכתיב", "(דברים", "ו,", "יג)", "את", "ה'", "אלהיך", "תירא", "ואותו", "תעבוד", "ההוא", "אזהרת", "עשה", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev flogged (negativeCommand positiveOnly : Bool) : Bool := negativeCommand && !positiveOnly

theorem textualCase (x : Bool) :
    ((words.drop 7).take 3 = ["לא", "תקלל", "חרש"]) ∧
    (flogged true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (n : Bool) :
    ((words.drop 42).take 4 = ["ההוא", "אזהרת", "עשה", "הוא"]) ∧
    (flogged n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NoLashesForAPositiveWarning
