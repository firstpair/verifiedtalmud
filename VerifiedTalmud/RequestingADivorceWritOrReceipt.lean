import VerifiedTalmud.Catalog
/-! 167a:8. Follow the clarification that both names must be known. For an unaccompanied requester the husband can request the writ, and the wife can request the receipt. Exclude the separate namesake case. In these two unaccompanied requests the husband bears the writing fee in both, including the wife’s receipt. -/
namespace Talmud.RequestingADivorceWritOrReceipt
open Catalog

def words : List String := ["מתני׳", "כותבין", "גט", "לאיש", "אע\"פ", "שאין", "אשתו", "עמו", "והשובר", "לאשה", "אע\"פ", "שאין", "בעלה", "עמה", "ובלבד", "שיהא", "מכירן", "והבעל", "נותן", "שכר"]
def context167bp10 : List String := ["אמר", "להו", "אביי", "הכי", "אמר", "רב", "שם", "האיש", "בגט", "והוא", "הדין", "לשם", "האשה", "שם", "האשה", "בשובר", "והוא", "הדין", "לשם", "האיש"]


def writeFor (writ husbandRequests bothKnown spousePresent : Bool) :=
  bothKnown && ((writ == husbandRequests) || spousePresent)
def payerHusband (_writ : Bool) := true

theorem absence (writ husband known : Bool) :
    ((context167bp10.drop 6).take 7 = ["שם", "האיש", "בגט", "והוא", "הדין", "לשם", "האשה"] ∧
     (context167bp10.drop 13).take 7 = ["שם", "האשה", "בשובר", "והוא", "הדין", "לשם", "האיש"] ∧
     (words.drop 1).take 7 = ["כותבין", "גט", "לאיש", "אע\"פ", "שאין", "אשתו", "עמו"] ∧
     (words.drop 8).take 9 = ["והשובר", "לאשה", "אע\"פ", "שאין", "בעלה", "עמה", "ובלבד", "שיהא", "מכירן"]) ∧
    ((writeFor writ husband known false = true ↔ known = true ∧ writ = husband)) := by
  refine ⟨by decide, ?_⟩
  cases writ <;> cases husband <;> cases known <;> decide

theorem cost (writ : Bool) :
    ((words.drop 17).take 3 = ["והבעל", "נותן", "שכר"]) ∧
    (writeFor writ writ true false = true ∧ (payerHusband writ = writ ↔ writ = true)) := by
  refine ⟨by decide, ?_⟩
  cases writ <;> decide

end Talmud.RequestingADivorceWritOrReceipt
