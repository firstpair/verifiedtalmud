import VerifiedTalmud.Catalog
/-! 50b:7. Of sale. No. -/
namespace Talmud.CancellationUncommon
open Catalog

def words : List String := ["בטול", "מקח", "לא", "שכיח"]

abbrev common4501 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["בטול"]) ∧
    (common4501 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["מקח", "לא", "שכיח"]) ∧
    (common4501 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CancellationUncommon
