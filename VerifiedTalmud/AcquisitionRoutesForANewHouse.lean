import VerifiedTalmud.Catalog
/-! 43a:4. Extract the four verbal markers in order. The last describes a gift received. Restrict the model to a qualifying new house. The rule here concerns return for an undedicated house only. -/
namespace Talmud.AcquisitionRoutesForANewHouse
open Catalog

def words : List String := ["מתני׳", "(דברים", "כ,", "ה)", "ודברו", "השוטרים", "אל", "העם", "לאמר", "מי", "האיש", "אשר", "בנה", "בית", "חדש", "ולא", "חנכו", "ילך", "וישוב", "לביתו", "וגו'", "אחד", "הבונה", "בית", "התבן", "בית", "הבקר", "בית", "העצים", "בית", "האוצרות", "אחד", "הבונה", "ואחד", "הלוקח", "ואחד", "היורש", "ואחד", "שנתן", "לו", "מתנה"]

abbrev routes66 := ["הבונה","הלוקח","היורש","שנתן"]
abbrev returns66 (route : String) (dedicated : Bool) := route ∈ routes66 ∧ dedicated = false

theorem textualCase  :
    ((words.drop 31).take 10 = ["אחד", "הבונה", "ואחד", "הלוקח", "ואחד", "היורש", "ואחד", "שנתן", "לו", "מתנה"]) ∧
    ((words.drop (words.idxOf "הלוקח" - 2)).filter (fun w => routes66.contains w) = routes66) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 9).take 8 = ["מי", "האיש", "אשר", "בנה", "בית", "חדש", "ולא", "חנכו"] ∧
     (words.drop 33).take 8 = ["ואחד", "הלוקח", "ואחד", "היורש", "ואחד", "שנתן", "לו", "מתנה"]) ∧
    ((returns66 "הבונה" d ↔ returns66 "הלוקח" d) ∧ (returns66 "היורש" d ↔ returns66 "הבונה" d) ∧ (returns66 "שנתן" d ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AcquisitionRoutesForANewHouse
