import VerifiedTalmud.Catalog
/-! 168a:7. The question concerns the scribe’s fee. The groom pays whether or not he is a scholar. The hypothetical alternative changes only the scholarly groom case. The answer rejects that shift. -/
namespace Talmud.TheScholarsBetrothalDocument
open Catalog

def words : List String := ["אין", "כותבין", "שטרי", "אירוסין", "וכו':", "פשיטא", "לא", "צריכא", "דאפילו", "צורבא", "מרבנן", "דניחא", "ליה", "לחמוה", "לקרוביה:"]

abbrev payer151 (benefitTransfers scholar : Bool) := if benefitTransfers && scholar then "family" else "groom"

theorem textualCase (s : Bool) :
    ((words.drop 0).take 5 = ["אין", "כותבין", "שטרי", "אירוסין", "וכו':"]) ∧
    (payer151 false s = "groom") := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 8).take 7 = ["דאפילו", "צורבא", "מרבנן", "דניחא", "ליה", "לחמוה", "לקרוביה:"]) ∧
    (payer151 false s ≠ payer151 true s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheScholarsBetrothalDocument
