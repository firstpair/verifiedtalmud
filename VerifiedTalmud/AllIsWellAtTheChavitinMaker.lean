import VerifiedTalmud.Catalog
/-! 28a:12–13. First flag: the group walking east found everything in order; second: the group walking west did. They meet at the place of the griddle-cake maker and say all is well. First flag: he sanctified his hands from the laver; second: his feet. -/
namespace Talmud.AllIsWellAtTheChavitinMaker
open Catalog

def paragraph12 : List String := ["נחלקו", "לשתי", "כיתות", "אלו", "מהלכין", "באכסדרה", "דרך", "מזרח", "ואלו", "מהלכין", "באכסדרה", "דרך", "מערב", "היו", "בודקין", "והולכים", "עד", "שמגיעים", "למקום", "עושה", "חביתים", "הגיעו", "אלו", "ואלו", "אמרו", "שלום", "הכל", "שלום", "העמידו", "עושה", "חביתים", "לעשות", "חביתים"]
def paragraph13 : List String := ["מי", "שזכה", "לתרום", "את", "המזבח", "הוא", "יתרום", "והם", "אומרים", "הוי", "זהיר", "שלא", "תגע", "בכלי", "עד", "שתקדש", "ידיך", "ורגליך", "מן", "הכיור", "והרי", "המחתה", "נתונה", "במקצוע", "בין", "הכבש", "למזבח", "במערבו", "של", "כבש"]

def words : List String := paragraph12 ++ paragraph13
abbrev allClear (eastOk westOk : Bool) : Bool := eastOk && westOk
abbrev mayTouch (handsWashed feetWashed : Bool) : Bool := handsWashed && feetWashed

theorem textualCase (w : Bool) :
    ((words.drop 24).take 4 = ["אמרו", "שלום", "הכל", "שלום"]) ∧
    (allClear true true = true ∧ allClear true false = false ∧ allClear false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    ((words.drop 42).take 11 = ["הוי", "זהיר", "שלא", "תגע", "בכלי", "עד", "שתקדש", "ידיך", "ורגליך", "מן", "הכיור"]) ∧
    (mayTouch true true = true ∧ mayTouch true false = false ∧ mayTouch false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AllIsWellAtTheChavitinMaker
