import VerifiedTalmud.Catalog
/-! 37b:3–4. The flag says whether he killed intentionally. Each verse covers the case the other misses. -/
namespace Talmud.TwoVersesForRansom
open Catalog

def paragraph3 : List String := ["(במדבר", "לה,", "לא)", "ולא", "תקחו", "כופר", "לנפש", "רוצח", "למה", "לי", "דאמר", "רחמנא", "לא", "תשקול", "ממונא", "מיניה", "ותפטריה", "מקטלא", "(במדבר", "לה,", "לב)", "לא", "תקחו", "כופר", "לנוס", "אל", "עיר", "מקלטו", "למה", "לי", "דאמר", "רחמנא", "לא", "תשקול", "ממונא", "מיניה", "ותפטריה", "מן", "גלות"]
def paragraph4 : List String := ["ותרי", "קראי", "למה", "לי", "חד", "בשוגג", "וחד", "במזיד", "וצריכי", "דאי", "אשמעינן", "מזיד", "משום", "דחמיר", "איסוריה", "אבל", "שוגג", "דלא", "חמיר", "איסוריה", "אימא", "לא", "ואי", "אשמעינן", "שוגג", "משום", "דליכא", "איבוד", "נשמה", "אבל", "מזיד", "דאיכא", "איבוד", "נשמה", "אימא", "לא", "צריכא"]

def words : List String := paragraph3 ++ paragraph4
abbrev byFirst2248 (intentional : Bool) := intentional
abbrev bySecond2248 (intentional : Bool) := !intentional

theorem textualCase  :
    ((words.drop 43).take 4 = ["חד", "בשוגג", "וחד", "במזיד"]) ∧
    (byFirst2248 false = false ∧ bySecond2248 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 47).take 7 = ["וצריכי", "דאי", "אשמעינן", "מזיד", "משום", "דחמיר", "איסוריה"]) ∧
    ((byFirst2248 i || bySecond2248 i) = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoVersesForRansom
