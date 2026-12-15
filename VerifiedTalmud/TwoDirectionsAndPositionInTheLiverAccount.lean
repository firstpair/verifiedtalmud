import VerifiedTalmud.Catalog
/-! 111a:8. Model inclusion of the three details in the reported preparation, without claiming a sufficient condition for dietary status. Treat the first two details as jointly required, without inferring temporal priority. -/
namespace Talmud.TwoDirectionsAndPositionInTheLiverAccount
open Catalog

def words : List String := ["אדהכי", "אשכח", "ההוא", "כבדא", "דהוה", "בה", "סמפונא", "דבליעא", "דמא", "אמר", "להו", "אמאי", "עבדיתו", "הכי", "אמרו", "ליה", "אלא", "היכי", "נעביד", "אמר", "להו", "קרעו", "שתי", "וערב", "וחיתוכא", "לתחת"]

abbrev described (lengthwise crosswise down : Bool) := lengthwise && crosswise && down

theorem textualCase (l c : Bool) :
    ((words.drop 14).take 5 = ["אמרו", "ליה", "אלא", "היכי", "נעביד"] ∧
     (words.drop 21).take 5 = ["קרעו", "שתי", "וערב", "וחיתוכא", "לתחת"]) ∧
    (described l c true ≠ described l c false ↔ l = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

theorem consequence (l c d : Bool) :
    ((words.drop 21).take 5 = ["קרעו", "שתי", "וערב", "וחיתוכא", "לתחת"]) ∧
    (described l c d = described c l d) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> cases d <;> decide

end Talmud.TwoDirectionsAndPositionInTheLiverAccount
