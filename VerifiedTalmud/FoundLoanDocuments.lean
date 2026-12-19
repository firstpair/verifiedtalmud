import VerifiedTalmud.Catalog
/-! 17a:20. Asked. The flag says whether a lien; not returned. -/
namespace Talmud.FoundLoanDocuments
open Catalog

def words : List String := ["מאי", "שנא", "מהא", "דתנן", "מצא", "שטרי", "חוב", "אם", "יש", "בהן", "אחריות", "נכסים", "לא", "יחזיר"]

abbrev returns4925 (lien : Bool) : Bool := !lien

theorem textualCase  :
    ((words.drop 4).take 3 = ["מצא", "שטרי", "חוב"]) ∧
    (returns4925 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["אם", "יש", "בהן", "אחריות", "נכסים", "לא", "יחזיר"]) ∧
    (returns4925 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundLoanDocuments
