import VerifiedTalmud.Catalog
/-! 34b:10. The flag says whether the recipient is unfit. He returns it. -/
namespace Talmud.FitPriestGaveToUnfit
open Catalog

def words : List String := ["קיבל", "הכשר", "ונתן", "לפסול", "כו':"]

abbrev returns2590 (unfit : Bool) : Bool := unfit

theorem textualCase  :
    ((words.drop 0).take 4 = ["קיבל", "הכשר", "ונתן", "לפסול"]) ∧
    (returns2590 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 5 = ["קיבל", "הכשר", "ונתן", "לפסול", "כו':"]) ∧
    (returns2590 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FitPriestGaveToUnfit
