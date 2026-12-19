import VerifiedTalmud.Catalog
/-! 34b:9. Pay. Pay, not collect. -/
namespace Talmud.OwnersPayNotCollect
open Catalog

def words : List String := ["ואומר", "שלם", "ישלם", "בעלים", "משלמין", "ואין", "בעלים", "נוטלין"]

abbrev collect4494 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואומר", "שלם", "ישלם"]) ∧
    (collect4494 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["בעלים", "משלמין", "ואין", "בעלים", "נוטלין"]) ∧
    (collect4494 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OwnersPayNotCollect
