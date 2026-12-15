import VerifiedTalmud.Catalog
/-! 29a:1. Hold other requirements fixed and assume a hearer must intend fulfillment. The request adds intent on the hearer’s behalf. Compare only the intent conditions for a person listening to another. -/
namespace Talmud.IntentOfTheShofarSounder
open Catalog

def words : List String := ["איכוון", "ותקע", "לי", "אלמא", "קסבר", "משמיע", "בעי", "כוונה"]

abbrev passesIntent (hearer sounder : Bool) := hearer && sounder

theorem textualCase (h : Bool) :
    ((words.drop 0).take 3 = ["איכוון", "ותקע", "לי"] ∧
     (words.drop 5).take 3 = ["משמיע", "בעי", "כוונה"]) ∧
    (passesIntent h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h s : Bool) :
    ((words.drop 3).take 5 = ["אלמא", "קסבר", "משמיע", "בעי", "כוונה"]) ∧
    (passesIntent h s ≠ h ↔ h = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.IntentOfTheShofarSounder
