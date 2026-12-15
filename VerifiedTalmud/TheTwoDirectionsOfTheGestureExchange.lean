import VerifiedTalmud.Catalog
/-! 5b:4. The respondent can explain his own gesture. Full understanding in this model also requires interpreting the reply. The objection concerns failure to understand what the other party signaled, irrespective of the first message. -/
namespace Talmud.TheTwoDirectionsOfTheGestureExchange
open Catalog

def words : List String := ["אמרו", "ליה", "לההוא", "מינא", "מאי", "אחויית", "ליה", "עמא", "דאהדרינהו", "מריה", "מיניה", "ומאי", "אחוי", "לך", "לא", "ידענא", "אמרו", "גברא", "דלא", "ידע", "מאי", "מחוו", "ליה", "במחוג", "יחוי", "קמי", "מלכא", "אפקוהו", "וקטלוהו"]

abbrev understands79 (sent received : Bool) := sent && received

theorem textualCase (r : Bool) :
    ((words.drop 4).take 3 = ["מאי", "אחויית", "ליה"] ∧
     (words.drop 11).take 5 = ["ומאי", "אחוי", "לך", "לא", "ידענא"]) ∧
    (understands79 true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    ((words.drop 17).take 10 = ["גברא", "דלא", "ידע", "מאי", "מחוו", "ליה", "במחוג", "יחוי", "קמי", "מלכא"]) ∧
    (understands79 s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheTwoDirectionsOfTheGestureExchange
