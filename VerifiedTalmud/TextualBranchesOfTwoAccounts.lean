import VerifiedTalmud.Catalog
/-! 69a:13, 69a:14. Record the Aramaic purpose headings in order, opening followed by healing. These are features of a historical account. No claim of safety or efficacy is made. In the following account the last alternative is conditional on failure of the preceding one. Model only that branching of the text. -/
namespace Talmud.TextualBranchesOfTwoAccounts
open Catalog

def paragraph13 : List String := ["לאיפתוחי", "לינפח", "ליה", "חבריה", "תחלי", "חיורתא", "בגילא", "דחיטתא", "לאסוקי", "ליתי", "עפרא", "מטולא", "דבית", "הכסא", "וניגבול", "בדובשא", "וניכול", "דמעלי", "ליה"]
def paragraph14 : List String := ["לברסם", "ליתי", "כי", "פיסתקא", "דנישדור", "וכי", "אמגוזא", "דחלבניתא", "דובשניתא", "ומלי", "תרוודא", "דובשא", "חיורא", "ומלי", "נטלא", "בת", "מחוזא", "חמרא", "נקידא", "ונישלוקינהו", "בהדי", "הדדי", "וכי", "בשיל", "נשדור", "בשיל", "ליה", "כוליה", "ואי", "לא", "ליתי", "רביעתא", "דחלבא", "דעיזא", "חיוורתי"]

def words : List String := paragraph13 ++ paragraph14
def headings := ["לאיפתוחי","לאסוקי"]
def branch (firstWorks : Bool) := if firstWorks then 0 else 1

theorem purposes  :
    ((words.drop 0).take 1 = ["לאיפתוחי"] ∧
     (words.drop 8).take 1 = ["לאסוקי"]) ∧
    (headings.length = 2 ∧ headings[0]? = some "לאיפתוחי" ∧ headings[1]? = some "לאסוקי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem otherwise (works : Bool) :
    ((words.drop 19).take 1 = ["לברסם"] ∧
     (words.drop 47).take 2 = ["ואי", "לא"]) ∧
    (branch works = 1 ↔ works = false) := by
  refine ⟨by decide, ?_⟩
  cases works <;> decide

end Talmud.TextualBranchesOfTwoAccounts
