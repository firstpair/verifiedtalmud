import VerifiedTalmud.Catalog
/-! 37a:17–19. Compare the wording retained in each version. Birth selects childbirth and false selects the skin affliction. Track the exclusion from the count in the text, without resolving the dispute over childbirth or completing the unfinished argument. -/
namespace Talmud.BirthAndTheTwoVersionsOfTheExclusion
open Catalog

def paragraph17 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דתניא", "מזובה", "מזובה", "ולא", "מנגעה", "מזובה", "ולא", "מלידתה", "ואביי", "אמר", "לך", "תני", "חדא", "מזובה", "ולא", "מנגעה", "ולא", "תתני", "ולא", "מלידתה"]
def paragraph18 : List String := ["ורבא", "האי", "מאי", "אי", "אמרת", "בשלמא", "מזובה", "ולא", "מלידתה", "איידי", "דאצטריך", "ליה", "לידה", "תנא", "נגעה", "אטו", "לידה", "אלא", "אי", "אמרת", "מזובה", "ולא", "מנגעה", "האי", "(ויקרא", "ט״ו:י״ג)", "מוכי", "יטהר", "הזב", "מזובו", "נפקא", "מזובו", "ולא", "מנגעו"]
def paragraph19 : List String := ["ואביי", "חד", "בזב", "וחד", "בזבה", "וצריכי", "דאי", "כתב", "רחמנא"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev versions := («rava»,«abaye»)
abbrev excluded (rava birth : Bool) := !birth || rava

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["ואביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבא", "מנא", "אמינא", "לה"] ∧
     (words.drop 7).take 6 = ["מזובה", "ולא", "מנגעה", "מזובה", "ולא", "מלידתה"] ∧
     (words.drop 13).take 5 = ["ואביי", "אמר", "לך", "תני", "חדא"]) ∧
    (versions = («rava»,«abaye») ∧ (excluded true b ≠ excluded false b ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 4 = ["ולא", "תתני", "ולא", "מלידתה"] ∧
     (words.drop 59).take 5 = ["ואביי", "חד", "בזב", "וחד", "בזבה"]) ∧
    (excluded r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BirthAndTheTwoVersionsOfTheExclusion
