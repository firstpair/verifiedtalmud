import VerifiedTalmud.Catalog
/-! 102a:4–5. As two cases: he remembered after the object left his hand, or he did not remember but it was caught; either exempts. Flags: remembered; caught. Words are missing: if it came to rest he is liable only where he forgot again before it landed. -/
namespace Talmud.ThrownAndThenRemembered
open Catalog

def paragraph4 : List String := ["והא", "זה", "הכלל", "דקתני", "אזריקה", "קתני", "אלא", "אמר", "רבא", "תרתי", "קתני", "הזורק", "ונזכר", "מאחר", "שיצתה", "מידו", "אי", "נמי", "לא", "נזכר", "וקלטה", "אחר", "או", "קלטה", "כלב", "או", "שנשרפה", "פטור"]
def paragraph5 : List String := ["רב", "אשי", "אמר", "חסורי", "מחסרא", "והכי", "קתני", "הזורק", "ונזכר", "מאחר", "שיצתה", "מידו", "קלטה", "אחר", "או", "קלטה", "כלב", "או", "שנשרפה", "פטור", "הא", "נחה", "חייב", "בד\"א", "שחזר", "ושכח", "אבל", "לא", "חזר", "ושכח", "פטור", "שכל", "חייבי", "חטאות", "אינן", "חייבין", "עד", "שתהא", "תחלתן", "וסופן", "שגגה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev exemptRava (remembered caught : Bool) := remembered || caught
abbrev liableAshi (rested forgotAgain : Bool) := rested && forgotAgain

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 2 = ["אמר", "רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 28).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 5 = ["אלא", "אמר", "רבא", "תרתי", "קתני"]) ∧
    (exemptRava true c = true ∧ exemptRava false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 28).take 5 = ["רב", "אשי", "אמר", "חסורי", "מחסרא"]) ∧
    (liableAshi r true = r ∧ liableAshi r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThrownAndThenRemembered
