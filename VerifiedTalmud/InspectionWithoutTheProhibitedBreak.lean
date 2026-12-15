import VerifiedTalmud.Catalog
/-! 11a:9. The objection uses the baraita’s classification of burning as outside the prohibition of breaking a bone. Successful inspection is a separate premise. Only if inspection succeeds does classifying the procedure as breaking defeat an otherwise available counterexample. -/
namespace Talmud.InspectionWithoutTheProhibitedBreak
open Catalog

def words : List String := ["ממאי", "דלמא", "דמנח", "גומרתא", "עליה", "וקלי", "ליה", "ובדיק", "ליה", "דתניא", "המחתך", "בגידים", "והשורף", "בעצמות", "אין", "בו", "משום", "שבירת", "עצם"]

abbrev counter79 (inspects breaksBone : Bool) := inspects && !breaksBone

theorem textualCase (i : Bool) :
    ((words.drop 1).take 8 = ["דלמא", "דמנח", "גומרתא", "עליה", "וקלי", "ליה", "ובדיק", "ליה"] ∧
     (words.drop 12).take 7 = ["והשורף", "בעצמות", "אין", "בו", "משום", "שבירת", "עצם"]) ∧
    (counter79 i false = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 7).take 2 = ["ובדיק", "ליה"] ∧
     (words.drop 14).take 5 = ["אין", "בו", "משום", "שבירת", "עצם"]) ∧
    (counter79 i false ≠ counter79 i true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.InspectionWithoutTheProhibitedBreak
