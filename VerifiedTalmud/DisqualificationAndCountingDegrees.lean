import VerifiedTalmud.Catalog
/-! 20a:5. Allow a numbered degree to imply disqualification. Two assignments still agree on the granted premise and differ on grading. The question tests the converse. Do not treat that converse as established. -/
namespace Talmud.DisqualificationAndCountingDegrees
open Catalog

def words : List String := ["ואלא", "דאיתכשר", "בחיבת", "הקודש", "אימור", "דמהניא", "ליה", "חיבת", "הקודש", "לאיפסולי", "גופיה", "למימנא", "ביה", "ראשון", "ושני", "נמי"]

abbrev coherent62 (invalid graded : Bool) := graded = true → invalid = true

theorem textualCase  :
    ((words.drop 4).take 7 = ["אימור", "דמהניא", "ליה", "חיבת", "הקודש", "לאיפסולי", "גופיה"]) ∧
    (coherent62 true false ∧ coherent62 true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i g : Bool) :
    ((words.drop 11).take 5 = ["למימנא", "ביה", "ראשון", "ושני", "נמי"]) ∧
    ((coherent62 i g ∧ (i = true → g = true)) ↔ i = g) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases g <;> decide

end Talmud.DisqualificationAndCountingDegrees
