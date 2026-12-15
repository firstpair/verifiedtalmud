import VerifiedTalmud.Catalog
/-! 28a:1. Hold the other requirements fixed. The model includes prompt discovery as the baseline implied by even after a long time. Outside this exception the model records only coverage by the prompt baseline. It leaves other grounds of validity open. -/
namespace Talmud.FindingTheDocumentAmongOnesBelongings
open Catalog

def words : List String := ["או", "שמצאו", "בין", "כליו", "אפילו", "לזמן", "מרובה", "כשר"]

abbrev protectedCase (among longDelay : Bool) := among && longDelay
abbrev supported (among longDelay : Bool) := among || !longDelay

theorem textualCase (d : Bool) :
    ((words.drop 0).take 8 = ["או", "שמצאו", "בין", "כליו", "אפילו", "לזמן", "מרובה", "כשר"]) ∧
    (supported true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a d : Bool) :
    ((words.drop 2).take 6 = ["בין", "כליו", "אפילו", "לזמן", "מרובה", "כשר"]) ∧
    (supported a d ≠ (!d) ↔ protectedCase a d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.FindingTheDocumentAmongOnesBelongings
