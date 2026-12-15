import VerifiedTalmud.Catalog
/-! 44b:13. Compress the reply into present disrespect and subsequent reconciliation. The temporary example ends with conciliation. In the two histories considered here a return to favor distinguishes the temporary case from the standing practice. -/
namespace Talmud.MomentaryAngerAndStandingDisrespect
open Catalog

def words : List String := ["ואני", "אומר", "אינה", "גנובה", "התם", "לפי", "שעתא", "הוא", "רתח", "עלה", "והדר", "מפייס", "לה", "הכא", "כל", "שעתא", "ושעתא", "בזלזולה", "קיימא"]

abbrev standing73 (now reconciles : Bool) := now && !reconciles

theorem textualCase (n : Bool) :
    ((words.drop 4).take 9 = ["התם", "לפי", "שעתא", "הוא", "רתח", "עלה", "והדר", "מפייס", "לה"]) ∧
    (standing73 n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (r : Bool) :
    ((words.drop 13).take 6 = ["הכא", "כל", "שעתא", "ושעתא", "בזלזולה", "קיימא"]) ∧
    (standing73 true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MomentaryAngerAndStandingDisrespect
