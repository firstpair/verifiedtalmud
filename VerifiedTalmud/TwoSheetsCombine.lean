import VerifiedTalmud.Catalog
/-! 14a:16. Yes. Combine. -/
namespace Talmud.TwoSheetsCombine
open Catalog

def words : List String := ["תא", "שמע", "שני", "סדינין", "מצטרפין"]

abbrev combine4970 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["תא", "שמע"]) ∧
    (combine4970 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["שני", "סדינין", "מצטרפין"]) ∧
    (combine4970 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSheetsCombine
