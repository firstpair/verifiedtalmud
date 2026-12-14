import VerifiedTalmud.Catalog
/-! 27b:6–7. Days are numbered from Sunday as 1, so Monday is 2 and Thursday 5. Friday is day 6 and Shabbat day 7. The fast on Friday is omitted out of respect for Shabbat, and on Shabbat itself all the more. -/
namespace Talmud.FastsOfTheMaamad
open Catalog

def paragraph6 : List String := ["ת\"ר", "אנשי", "משמר", "היו", "מתפללין", "על", "קרבן", "אחיהם", "שיתקבל", "ברצון", "ואנשי", "מעמד", "מתכנסין", "לבית", "הכנסת", "ויושבין", "ד'", "תעניות", "בשני", "בשבת", "בשלישי", "ברביעי", "ובחמישי", "בשני", "על", "יורדי", "הים", "בשלישי", "על", "הולכי", "מדברות"]
def paragraph7 : List String := ["ברביעי", "על", "אסכרא", "שלא", "תיפול", "על", "התינוקות", "בחמישי", "על", "עוברות", "ומיניקות", "עוברות", "שלא", "יפילו", "מיניקות", "שיניקו", "את", "בניהם", "ובערב", "שבת", "לא", "היו", "מתענין", "מפני", "כבוד", "השבת", "ק\"ו", "בשבת", "עצמה"]

def words : List String := paragraph6 ++ paragraph7
abbrev fasts (day : Nat) : Bool := 2 ≤ day && day ≤ 5

theorem textualCase  :
    ((words.drop 18).take 5 = ["בשני", "בשבת", "בשלישי", "ברביעי", "ובחמישי"]) ∧
    (((List.range 8).filter fasts).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 49).take 8 = ["ובערב", "שבת", "לא", "היו", "מתענין", "מפני", "כבוד", "השבת"]) ∧
    (fasts 6 = false ∧ fasts 7 = false ∧ fasts 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FastsOfTheMaamad
