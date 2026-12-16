import VerifiedTalmud.Catalog
/-! 47b:3. Hold the other territorial conditions fixed. The argument identifies Syria with the individual case and denies that this form suffices for the status in question. The proposed distinction permits different territorial premises. Only the individual case depends on accepting individual conquest. -/
namespace Talmud.SyriaAndTheScopeOfTheLandInference
open Catalog

def words : List String := ["הכא", "נמי", "בסוריא", "וקסבר", "כיבוש", "יחיד", "לא", "שמיה", "כיבוש"]

abbrev applicable170 (individual counts : Bool) := !individual || counts

theorem textualCase (i : Bool) :
    ((words.drop 0).take 3 = ["הכא", "נמי", "בסוריא"] ∧
     (words.drop 4).take 5 = ["כיבוש", "יחיד", "לא", "שמיה", "כיבוש"]) ∧
    (applicable170 i true ≠ applicable170 i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    ((words.drop 3).take 6 = ["וקסבר", "כיבוש", "יחיד", "לא", "שמיה", "כיבוש"]) ∧
    (applicable170 false c = true ∧ applicable170 true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SyriaAndTheScopeOfTheLandInference
