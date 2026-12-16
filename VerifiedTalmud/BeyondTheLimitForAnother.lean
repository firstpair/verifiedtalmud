import VerifiedTalmud.Catalog
/-! 25a:1. Hold other Festival restrictions absent and vary whether the gift crossed the limit. For the gift brought from outside, only the person for whom it came is restricted on this ground. -/
namespace Talmud.BeyondTheLimitForAnother
open Catalog

def words : List String := ["חוץ", "לתחום", "אסור", "והבא", "בשביל", "ישראל", "זה", "מותר", "לישראל", "אחר"]

abbrev barred527 (outside intended : Bool) := outside && intended

theorem textualCase (o : Bool) :
    ((words.drop 0).take 3 = ["חוץ", "לתחום", "אסור"]) ∧
    (barred527 o true = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (i : Bool) :
    ((words.drop 3).take 7 = ["והבא", "בשביל", "ישראל", "זה", "מותר", "לישראל", "אחר"]) ∧
    (barred527 true i = false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BeyondTheLimitForAnother
