import VerifiedTalmud.Catalog
/-! 76b:5. Hold timing fixed. Test only the defect under discussion and require it to have occurred before slaughter. Adopt its stated inference about timing as a premise of this textual model. -/
namespace Talmud.TheNeedleAndTheTimingOfThePerforation
open Catalog

def words : List String := ["מיתיבי", "מחט", "שנמצאת", "בעובי", "בית", "הכוסות", "מצד", "אחד", "כשרה", "משני", "צדדין", "טריפה", "נמצא", "עליה", "קורט", "דם", "בידוע", "שהוא", "לפני", "שחיטה", "לא", "נמצא", "עליה", "קורט", "דם", "בידוע", "שהוא", "לאחר", "שחיטה"]

abbrev disqualifies (throughWall before : Bool) := throughWall && before
abbrev inferredBefore (blood : Bool) := blood

theorem textualCase (t : Bool) :
    ((words.drop 6).take 6 = ["מצד", "אחד", "כשרה", "משני", "צדדין", "טריפה"]) ∧
    (disqualifies true t ≠ disqualifies false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    ((words.drop 12).take 8 = ["נמצא", "עליה", "קורט", "דם", "בידוע", "שהוא", "לפני", "שחיטה"] ∧
     (words.drop 20).take 9 = ["לא", "נמצא", "עליה", "קורט", "דם", "בידוע", "שהוא", "לאחר", "שחיטה"]) ∧
    (disqualifies true (inferredBefore b) = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheNeedleAndTheTimingOfThePerforation
