import VerifiedTalmud.Catalog
/-! 62a:12. The discussion at 62a:7 ties fear of dispossession to a full rental. The answer offers an independent concern about sorcery. Test the two proposed motives in this discussion alone. -/
namespace Talmud.TwoReasonsToDeclineTheRental
open Catalog

def words : List String := ["אלא", "למ\"ד", "שכירות", "רעועה", "בעינן", "מאי", "איכא", "למימר", "אפי'", "הכי", "חשיש", "עכו\"ם", "לכשפים", "ולא", "מוגר"]

abbrev decline2051 (full possession sorcery : Bool) := (full && possession) || sorcery

theorem textualCase (p s : Bool) :
    ((words.drop 0).take 8 = ["אלא", "למ\"ד", "שכירות", "רעועה", "בעינן", "מאי", "איכא", "למימר"] ∧
     (words.drop 10).take 5 = ["חשיש", "עכו\"ם", "לכשפים", "ולא", "מוגר"]) ∧
    (decline2051 false p s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (p s : Bool) :
    ((words.drop 8).take 7 = ["אפי'", "הכי", "חשיש", "עכו\"ם", "לכשפים", "ולא", "מוגר"]) ∧
    (decline2051 true p s ≠ decline2051 false p s ↔ p = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.TwoReasonsToDeclineTheRental
