import VerifiedTalmud.Catalog
/-! 15b:4–5. Compare the purchaser’s power to discharge the creditor with cash before introducing exclusive designation. The answer blocks the premise of the argument for retaining land equal to the improvement. -/
namespace Talmud.ExclusiveLandAndTheBuyersCashArgument
open Catalog

def paragraph4 : List String := ["הניחא", "למ\"ד", "אי", "אית", "ליה", "זוזי", "ללוקח", "לא", "מצי", "מסליק", "ליה", "לבעל", "חוב", "שפיר", "אלא", "למאן", "דאמר", "כי", "אית", "ליה", "זוזי", "ללוקח", "מצי", "מסליק", "ליה", "לבעל", "חוב", "נימא", "ליה", "אילו", "הוה", "לי", "זוזי", "הוה", "מסלקינך", "מכולה", "ארעא", "השתא", "דלית", "לי", "זוזי", "הב", "לי", "גרבא", "דארעא", "בארעא", "שיעור", "שבחאי"]
def paragraph5 : List String := ["הכא", "במאי", "עסקינן", "כגון", "שעשאו", "אפותיקי", "דאמר", "ליה", "לא", "יהא", "לך", "פרעון", "אלא", "מזו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev redeem (permits cash exclusiveLand : Bool) := permits && cash && !exclusiveLand

theorem textualCase (c : Bool) :
    ((words.drop 2).take 11 = ["אי", "אית", "ליה", "זוזי", "ללוקח", "לא", "מצי", "מסליק", "ליה", "לבעל", "חוב"] ∧
     (words.drop 17).take 10 = ["כי", "אית", "ליה", "זוזי", "ללוקח", "מצי", "מסליק", "ליה", "לבעל", "חוב"]) ∧
    (redeem true c false ≠ redeem false c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p c : Bool) :
    ((words.drop 51).take 11 = ["כגון", "שעשאו", "אפותיקי", "דאמר", "ליה", "לא", "יהא", "לך", "פרעון", "אלא", "מזו:"]) ∧
    (redeem p c true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.ExclusiveLandAndTheBuyersCashArgument
