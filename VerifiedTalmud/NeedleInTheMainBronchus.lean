import VerifiedTalmud.Catalog
/-! 48b:10. The two coordinates record reasons to withhold permission and prohibition respectively. Silence here leaves the case undecided. Hold the judges’ restrictive prior ruling fixed. The main bronchus suggests a route requiring no puncture. -/
namespace Talmud.NeedleInTheMainBronchus
open Catalog

def words : List String := ["ההיא", "מחטא", "דאישתכח", "בסמפונא", "רבה", "דריאה", "אתיוה", "לקמיה", "דרבנן", "טרופאי", "לא", "אמרו", "בה", "לא", "איסור", "ולא", "היתר", "היתר", "לא", "אמרי", "בה", "כשמעתייהו", "איסור", "נמי", "לא", "אמרי", "בה", "כיון", "דבסמפונא", "רבה", "אישתכח", "אימא", "סמפונא", "נקט", "ואתאי"]

abbrev withholding (strict airwayPossible : Bool) := (strict, airwayPossible)

theorem textualCase  :
    ((words.drop 3).take 3 = ["בסמפונא", "רבה", "דריאה"] ∧
     (words.drop 10).take 7 = ["לא", "אמרו", "בה", "לא", "איסור", "ולא", "היתר"]) ∧
    (withholding true true = (true,true) ∧ withholding true true ≠ withholding true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 17).take 5 = ["היתר", "לא", "אמרי", "בה", "כשמעתייהו"] ∧
     (words.drop 31).take 4 = ["אימא", "סמפונא", "נקט", "ואתאי"]) ∧
    ((withholding true r).1 = true ∧ ((withholding true r).2 ≠ (withholding true false).2 ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NeedleInTheMainBronchus
