import VerifiedTalmud.Catalog
/-! 175b:1. The flag says whether witnesses signed. Only unsold property. -/
namespace Talmud.DebtorsOwnHandwriting
open Catalog

def words : List String := ["הוציא", "עליו", "כתב", "ידו", "שהוא", "חייב", "לו", "גובה", "מנכסים", "בני", "חורין"]

abbrev collectsFrom2722 (witnesses : Bool) : String := if witnesses then "sold" else "free"

theorem textualCase  :
    ((words.drop 0).take 7 = ["הוציא", "עליו", "כתב", "ידו", "שהוא", "חייב", "לו"]) ∧
    (collectsFrom2722 false = "free") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["גובה", "מנכסים", "בני", "חורין"]) ∧
    (collectsFrom2722 false = "free") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DebtorsOwnHandwriting
