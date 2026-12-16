import VerifiedTalmud.Catalog
/-! 50b:11. Within this needle case the one-sided finding leaves the animal kosher. The unfinished clause concludes on 51a. A trace of blood distinguishes an earlier perforation from one after slaughter. -/
namespace Talmud.ReticulumAndTheBloodTrace
open Catalog

def words : List String := ["המסס", "ובית", "הכוסות:", "תנו", "רבנן", "מחט", "שנמצאת", "בעובי", "בית", "הכוסות", "מצד", "אחד", "כשרה", "משני", "צדדים", "טרפה", "נמצא", "עליה", "קורט", "דם"]

abbrev disqualifies577 (through blood : Bool) := through && blood

theorem textualCase (b : Bool) :
    ((words.drop 10).take 3 = ["מצד", "אחד", "כשרה"]) ∧
    (disqualifies577 false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 13).take 7 = ["משני", "צדדים", "טרפה", "נמצא", "עליה", "קורט", "דם"]) ∧
    (disqualifies577 true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ReticulumAndTheBloodTrace
