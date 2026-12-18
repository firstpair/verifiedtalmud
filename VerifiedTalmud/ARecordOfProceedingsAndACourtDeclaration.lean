import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoSignedForThree
/-! 29b:22. The admission record continues at 30a:1. Compare its opening formula alone with the designation discussed at 30a:3. Use the two-signature model at 30a:2–3. Hold the opening words fixed and vary only the express designation. -/
namespace Talmud.ARecordOfProceedingsAndACourtDeclaration
open Catalog

def words : List String := ["ההיא", "אודיתא", "דהוה", "כתב", "ביה", "דוכרן", "פיתגמי"]

abbrev concern1708 := Talmud.TwoSignedForThree.fearErringCourt

theorem textualCase  :
    ((words.drop 0).take 7 = ["ההיא", "אודיתא", "דהוה", "כתב", "ביה", "דוכרן", "פיתגמי"]) ∧
    (words.drop 5 = ["דוכרן","פיתגמי"] ∧ "דינא" ∉ words) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 5).take 2 = ["דוכרן", "פיתגמי"]) ∧
    (concern1708 t false ≠ concern1708 t true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ARecordOfProceedingsAndACourtDeclaration
